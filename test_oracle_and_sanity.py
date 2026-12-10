"""
Comprehensive sanity checks for the C++ EFX oracle, Bad_a encodings, and mathematical reductions
following arXiv:2609.10585 Section 4.3 + Appendix A ground-truth verification.
"""
from fractions import Fraction
import random
import z3

from efx_common import (
    bad_clause_z3,
    build_canonical_constraints,
    decode_alloc,
    encode_alloc,
    find_efx_for_matrix,
    is_efx_exact,
)


def eval_z3_expr_on_matrix(expr, C_vars, C_frac):
    subs = [
        (C_vars[i][g], z3.RealVal(f"{C_frac[i][g].numerator}/{C_frac[i][g].denominator}"))
        for i in range(3)
        for g in range(len(C_frac[0]))
    ]
    res = z3.simplify(z3.substitute(expr, subs))
    assert z3.is_true(res) or z3.is_false(res), f"Did not simplify to bool: {res}"
    return z3.is_true(res)


def test_zhang_appendix_occupancy_examples():
    examples = [
        (
            [
                [5, 6, 10, 1, 2, 6, 6],
                [1, 5, 6, 2, 3, 4, 4],
                [4, 5, 6, 4, 4, 1, 3],
            ],
            {(3, 2, 2)},
            64,
        ),
        (
            [
                [42, 943, 37, 16, 34, 1041, 987],
                [3118, 24680, 6203, 6302, 6137, 21793, 34067],
                [6116, 21754, 3058, 6174, 3232, 18609, 30957],
            ],
            {(3, 3, 1)},
            21,
        ),
        (
            [
                [8, 330, 6, 0, 159, 191, 346],
                [621, 1071, 507, 4582, 38, 1502, 1559],
                [0, 525, 0, 8, 24, 513, 1010],
            ],
            {(4, 2, 1)},
            8,
        ),
        (
            [
                [4, 1, 2, 1, 0, 9, 53],
                [0, 6, 59, 0, 71, 142, 142],
                [3, 0, 0, 62, 3, 71, 71],
            ],
            {(5, 1, 1)},
            6,
        ),
    ]
    for idx, (mat, expected_occ, expected_count) in enumerate(examples):
        C_frac = [[Fraction(x) for x in row] for row in mat]
        efx_list, total_cnt, exact_used = find_efx_for_matrix(C_frac, max_k=500)
        # Double check exhaustively with is_efx_exact
        exact_all = [
            decode_alloc(code, 7)
            for code in range(3**7)
            if is_efx_exact(C_frac, decode_alloc(code, 7))
        ]
        assert len(exact_all) == expected_count, (idx, len(exact_all), expected_count)
        assert total_cnt == expected_count, (idx, total_cnt, expected_count)
        assert len(efx_list) == expected_count
        occs = {tuple(sorted([a.count(0), a.count(1), a.count(2)], reverse=True)) for a in exact_all}
        assert occs == expected_occ, (idx, occs, expected_occ)
    print("PASS: Appendix A occupancy examples (counts 64, 21, 8, 6 exact match!)")


def test_bad_clauses_and_bug_detection():
    rng = random.Random(20260910)
    m = 8
    C_vars = [[z3.Real(f"c_{i}_{g}") for g in range(m)] for i in range(3)]
    all_allocs = [decode_alloc(code, m) for code in range(3**m)]
    # Prebuild a sample of 400 allocations plus edge cases (empty bundles, singletons)
    sample_allocs = all_allocs[:100] + rng.sample(all_allocs, 400)

    # Generate 10 diverse rational matrices (with zeros, ties, etc.)
    mats = []
    for k in range(10):
        mat = []
        for i in range(3):
            if k < 4:
                row = [Fraction(rng.choice([0, 0, 1, 2, 3, 5]), rng.choice([1, 2, 3])) for _ in range(m)]
            else:
                row = [Fraction(rng.randint(0, 20), rng.randint(1, 7)) for _ in range(m)]
            if sum(row) == 0:
                row[i] = Fraction(1)
            mat.append(row)
        mats.append(mat)

    # Test exact agreement on 8 matrices x all 6561 allocs? Let's test 8 matrices x 500 allocs + 2 matrices x all 6561
    # Actually evaluating 6561 simplified Z3 expressions takes a few seconds, let's check fast Python evaluator matching Z3 AST structure
    # Wait: let's actually evaluate Z3 bad_clause_z3 on 4 matrices x 300 allocs directly using Z3 substitute!
    for mat in mats[:4]:
        for a in sample_allocs[:150]:
            b1 = bad_clause_z3(C_vars, a, include_self=False)
            b2 = bad_clause_z3(C_vars, a, include_self=True)
            v1 = eval_z3_expr_on_matrix(b1, C_vars, mat)
            v2 = eval_z3_expr_on_matrix(b2, C_vars, mat)
            truth = not is_efx_exact(mat, a)
            assert v1 == truth, f"Mismatch v1={v1} truth={truth} for a={a}"
            assert v2 == truth, f"Mismatch v2={v2} truth={truth} for a={a}"
    print("PASS: Bad_a (both include_self=False and include_self=True) matches exact Fraction EFX on 600 (matrix, alloc) pairs")

    # Test bug detectors: 5 plausible mistakes must be caught against is_efx_exact
    def bug_goods(C, a):
        # Removing from envied bundle X_j instead of X_i
        bundles = ([], [], [])
        for g, o in enumerate(a): bundles[o].append(g)
        for i in range(3):
            if not bundles[i]: continue
            si = sum(C[i][g] for g in bundles[i])
            for j in range(3):
                if j == i: continue
                sj = sum(C[i][g] for g in bundles[j])
                for g in bundles[j]:
                    if si > sj - C[i][g]:
                        return True
        return False

    def bug_skip_zero(C, a):
        bundles = ([], [], [])
        for g, o in enumerate(a): bundles[o].append(g)
        for i in range(3):
            si = sum(C[i][g] for g in bundles[i])
            for j in range(3):
                if j == i: continue
                sj = sum(C[i][g] for g in bundles[j])
                for g in bundles[i]:
                    if C[i][g] > 0 and si - C[i][g] > sj:
                        return True
        return False

    def bug_ge(C, a):
        bundles = ([], [], [])
        for g, o in enumerate(a): bundles[o].append(g)
        for i in range(3):
            si = sum(C[i][g] for g in bundles[i])
            for j in range(3):
                if j == i: continue
                sj = sum(C[i][g] for g in bundles[j])
                for g in bundles[i]:
                    if si - C[i][g] >= sj:
                        return True
        return False

    def bug_row_j(C, a):
        bundles = ([], [], [])
        for g, o in enumerate(a): bundles[o].append(g)
        for i in range(3):
            si = sum(C[i][g] for g in bundles[i])
            for j in range(3):
                if j == i: continue
                sj = sum(C[j][g] for g in bundles[j])
                for g in bundles[i]:
                    if si - C[i][g] > sj:
                        return True
        return False

    def bug_no_remove(C, a):
        bundles = ([], [], [])
        for g, o in enumerate(a): bundles[o].append(g)
        for i in range(3):
            if not bundles[i]: continue
            si = sum(C[i][g] for g in bundles[i])
            for j in range(3):
                if j == i: continue
                sj = sum(C[i][g] for g in bundles[j])
                if si > sj:
                    return True
        return False

    for name, fn in [
        ("goods_removal", bug_goods),
        ("skip_zero", bug_skip_zero),
        ("ge_instead_of_gt", bug_ge),
        ("row_j_cost", bug_row_j),
        ("no_remove", bug_no_remove),
    ]:
        caught = False
        for mat in mats:
            for a in sample_allocs:
                if fn(mat, a) != (not is_efx_exact(mat, a)):
                    caught = True
                    break
            if caught:
                break
        assert caught, f"Failed to detect bug: {name}"
    print("PASS: All 5 plausible encoding bugs reliably caught")


def test_canonical_reductions_and_kms():
    rng = random.Random(42)
    m = 9
    # Test zero-row lemma on 500 random matrices with a zero row
    for _ in range(500):
        z = rng.randrange(3)
        C = [
            [Fraction(0) if i == z else Fraction(rng.randint(0, 100), rng.randint(1, 5)) for _ in range(m)]
            for i in range(3)
        ]
        others = [i for i in range(3) if i != z]
        alloc = [z] * m
        alloc[0] = others[0]
        alloc[1] = others[1]
        assert is_efx_exact(C, tuple(alloc))
    print("PASS: Zero-row lemma verified on 500 m=9 instances")

    # Test canonicalization (row scaling + disjoint argmin placement + agent_diag_sort + col sort)
    # on 200 random disjoint-argmin matrices, verify Z3 canonical constraints hold AND EFX existence matches
    C_vars, cons_zhang = build_canonical_constraints(m, disjoint_argmins=True, encoding="zhang")
    C_vars_alt, cons_alt = build_canonical_constraints(m, disjoint_argmins=True, encoding="alt", agent_diag_sort=True)

    checked_disjoint = 0
    for _ in range(2000):
        C = [[Fraction(rng.randint(0, 20), rng.randint(1, 5)) for _ in range(m)] for _ in range(3)]
        if any(sum(r) == 0 for r in C):
            continue
        Ls = [{g for g in range(m) if C[i][g] == min(C[i])} for i in range(3)]
        if Ls[0] & Ls[1] or Ls[0] & Ls[2] or Ls[1] & Ls[2]:
            continue
        checked_disjoint += 1
        # Canonicalize:
        # 1. Pick e_i in L_i, move to 0, 1, 2
        e = [min(Ls[i]) for i in range(3)]
        rest = [g for g in range(m) if g not in e]
        perm_cols = e + rest
        C1 = [[C[i][g] for g in perm_cols] for i in range(3)]
        # 2. Scale rows to sum 1
        C2 = [[x / sum(row) for x in row] for row in C1]
        # 3. For alt with agent_diag_sort: sort agents by C2[i][i] and permute cols 0,1,2 correspondingly
        pi = sorted(range(3), key=lambda i: C2[i][i])
        C3 = []
        for i_new in range(3):
            i_old = pi[i_new]
            row_new = [C2[i_old][pi[j_new]] for j_new in range(3)] + C2[i_old][3:]
            C3.append(row_new)
        # 4. Sort cols 3..m-1 (increasing for zhang, decreasing for alt)
        cols_rest_zhang = sorted(range(3, m), key=lambda g: (C2[0][g], C2[1][g], C2[2][g]))
        C_z = [C2[i][:3] + [C2[i][g] for g in cols_rest_zhang] for i in range(3)]

        cols_rest_alt = sorted(range(3, m), key=lambda g: (C3[0][g], C3[1][g], C3[2][g]), reverse=True)
        C_a = [C3[i][:3] + [C3[i][g] for g in cols_rest_alt] for i in range(3)]

        # Evaluate ALL canonical constraints in Z3
        s_z = z3.Solver()
        s_z.add(cons_zhang)
        for i in range(3):
            for g in range(m):
                s_z.add(C_vars[i][g] == z3.RealVal(f"{C_z[i][g].numerator}/{C_z[i][g].denominator}"))
        assert s_z.check() == z3.sat

        s_a = z3.Solver()
        s_a.add(cons_alt)
        for i in range(3):
            for g in range(m):
                s_a.add(C_vars_alt[i][g] == z3.RealVal(f"{C_a[i][g].numerator}/{C_a[i][g].denominator}"))
        assert s_a.check() == z3.sat

        # Also verify EFX allocation existence matches
        efx_orig, _, _ = find_efx_for_matrix(C, max_k=5)
        efx_alt, _, _ = find_efx_for_matrix(C_a, max_k=5)
        assert bool(efx_orig) == bool(efx_alt)
        if checked_disjoint >= 30:
            break

    print(f"PASS: Canonical reductions verified on {checked_disjoint} disjoint-argmin m=9 instances")

    # Test our constructive KMS Lemma 4.2 insertion on 100 shared-cheapest-chore instances (m=9 from m=8)
    tested_shared = 0
    for _ in range(1000):
        C = [[Fraction(rng.randint(0, 15), rng.randint(1, 4)) for _ in range(m)] for _ in range(3)]
        Ls = [{g for g in range(m) if C[i][g] == min(C[i])} for i in range(3)]
        shared_pair = None
        for p in range(3):
            for q in range(p + 1, 3):
                inter = Ls[p] & Ls[q]
                if inter:
                    shared_pair = (p, q, min(inter))
                    break
            if shared_pair:
                break
        if not shared_pair:
            continue
        p, q, e = shared_pair
        r = 3 - p - q
        # Delete e to form m=8 instance
        rem = [g for g in range(m) if g != e]
        C_sub = [[C[i][g] for g in rem] for i in range(3)]
        efx_sub, _, _ = find_efx_for_matrix(C_sub, max_k=1)
        assert efx_sub, "m=8 instance should have an EFX allocation"
        a_sub = efx_sub[0]
        bundles = {0: [], 1: [], 2: []}
        for idx, owner in enumerate(a_sub):
            bundles[owner].append(rem[idx])

        # Try inserting e into one of the 3 bundles and permuting assignment of bundles to agents!
        import itertools
        found_insertion = False
        for target_u in range(3):
            new_b = {u: list(bundles[u]) for u in range(3)}
            new_b[target_u].append(e)
            for perm in itertools.permutations(range(3)):
                # perm[i] is the bundle given to agent i
                a_cand = [0] * m
                for i in range(3):
                    for g in new_b[perm[i]]:
                        a_cand[g] = i
                if is_efx_exact(C, tuple(a_cand)):
                    found_insertion = True
                    break
            if found_insertion:
                break
        assert found_insertion, "KMS Lemma 4.2 insertion failed!"
        tested_shared += 1
        if tested_shared >= 50:
            break
    print(f"PASS: KMS Lemma 4.2 insertion verified on {tested_shared} shared-cheapest-chore m=9 instances")


if __name__ == "__main__":
    test_zhang_appendix_occupancy_examples()
    test_bad_clauses_and_bug_detection()
    test_canonical_reductions_and_kms()
