"""
Exact Rational Farkas Decision-Tree Certificate Builder and Zero-Trust Verifier
for 3-Agent Chores EFX (Alt homogeneous encoding: all inequalities a^T x >= 0 or > 0).
"""
from fractions import Fraction
import json
import sys
import time
import z3


def make_var_idx(m: int):
    return {(i, g): i * m + g for i in range(3) for g in range(m)}


class LinIneq:
    __slots__ = ("coeffs", "strict", "desc")

    def __init__(self, coeffs: dict[int, int], strict: bool, desc: str = ""):
        # Canonicalize: store sparse dict {var_idx: int_coeff} dropping zeros
        self.coeffs = {k: v for k, v in coeffs.items() if v != 0}
        self.strict = strict
        self.desc = desc

    def to_z3(self, flat_vars):
        if not self.coeffs:
            return z3.BoolVal(not self.strict)
        terms = []
        for idx, c in self.coeffs.items():
            if c == 1:
                terms.append(flat_vars[idx])
            elif c == -1:
                terms.append(-flat_vars[idx])
            else:
                terms.append(c * flat_vars[idx])
        expr = terms[0] if len(terms) == 1 else z3.Sum(terms)
        return (expr > 0) if self.strict else (expr >= 0)

    def negate(self):
        # !(a^T x >= 0) is (-a)^T x > 0; !(a^T x > 0) is (-a)^T x >= 0
        return LinIneq({k: -v for k, v in self.coeffs.items()}, not self.strict, f"not({self.desc})")


def build_alt_clauses(m: int, core_allocs: list[tuple[int, ...]]):
    """
    Return (unit_ineqs, disj_clauses) for 'alt' encoding + core_allocs.
    Each disj_clause is a list of branches, where each branch is a list[LinIneq].
    Every single LinIneq has RHS == 0 (homogeneous!).
    """
    vmap = make_var_idx(m)
    units: list[LinIneq] = []
    disjs: list[tuple[str, list[list[LinIneq]]]] = []

    # 1. Nonnegativity: c_{ig} >= 0
    for i in range(3):
        for g in range(m):
            units.append(LinIneq({vmap[(i, g)]: 1}, False, f"c_{i}_{g}>=0"))

    # 2. Positive row sums: sum_g c_{ig} > 0
    for i in range(3):
        units.append(LinIneq({vmap[(i, g)]: 1 for g in range(m)}, True, f"sum_row_{i}>0"))

    # 3. c_{ii} <= c_{ig} -> c_{ig} - c_{ii} >= 0
    for i in range(3):
        for g in range(m):
            if g != i:
                units.append(LinIneq({vmap[(i, g)]: 1, vmap[(i, i)]: -1}, False, f"c_{i}_{g}>=c_{i}_{i}"))

    # 4. Disjoint argmins
    for p in range(3):
        for q in range(p + 1, 3):
            for g in range(m):
                if g == p:
                    units.append(LinIneq({vmap[(q, p)]: 1, vmap[(q, q)]: -1}, True, f"c_{q}_{p}>c_{q}_{q}"))
                elif g == q:
                    units.append(LinIneq({vmap[(p, q)]: 1, vmap[(p, p)]: -1}, True, f"c_{p}_{q}>c_{p}_{p}"))
                else:
                    b1 = [LinIneq({vmap[(p, g)]: 1, vmap[(p, p)]: -1}, True, f"c_{p}_{g}>c_{p}_{p}")]
                    b2 = [LinIneq({vmap[(q, g)]: 1, vmap[(q, q)]: -1}, True, f"c_{q}_{g}>c_{q}_{q}")]
                    disjs.append((f"disj_{p}_{q}_{g}", [b1, b2]))

    # 5. diag_sort: c_{00} <= c_{11} <= c_{22}
    units.append(LinIneq({vmap[(1, 1)]: 1, vmap[(0, 0)]: -1}, False, "c_1_1>=c_0_0"))
    units.append(LinIneq({vmap[(2, 2)]: 1, vmap[(1, 1)]: -1}, False, "c_2_2>=c_1_1"))

    # 6. Decreasing lex columns 3..m-1
    for g in range(3, m - 1):
        # K_g >=_lex K_{g+1}
        d0_gt = LinIneq({vmap[(0, g)]: 1, vmap[(0, g + 1)]: -1}, True, f"c_0_{g}>c_0_{g+1}")
        d0_ge = LinIneq({vmap[(0, g)]: 1, vmap[(0, g + 1)]: -1}, False, f"c_0_{g}>=c_0_{g+1}")
        d0_le = LinIneq({vmap[(0, g + 1)]: 1, vmap[(0, g)]: -1}, False, f"c_0_{g+1}>=c_0_{g}")
        d1_gt = LinIneq({vmap[(1, g)]: 1, vmap[(1, g + 1)]: -1}, True, f"c_1_{g}>c_1_{g+1}")
        d1_ge = LinIneq({vmap[(1, g)]: 1, vmap[(1, g + 1)]: -1}, False, f"c_1_{g}>=c_1_{g+1}")
        d1_le = LinIneq({vmap[(1, g + 1)]: 1, vmap[(1, g)]: -1}, False, f"c_1_{g+1}>=c_1_{g}")
        d2_ge = LinIneq({vmap[(2, g)]: 1, vmap[(2, g + 1)]: -1}, False, f"c_2_{g}>=c_2_{g+1}")
        disjs.append((f"lex_{g}_{g+1}", [[d0_gt], [d0_ge, d0_le, d1_gt], [d0_ge, d0_le, d1_ge, d1_le, d2_ge]]))

    # 7. Bad_a clauses (pruned, proven equivalent to full Bad_a)
    for idx, a in enumerate(core_allocs):
        bundles = ([], [], [])
        for g, owner in enumerate(a):
            bundles[owner].append(g)
        branches = []
        for i in range(3):
            Xi = bundles[i]
            if len(Xi) <= 1:
                continue
            if i in Xi:
                cand_g = [i]
            elif i == 0:
                rem = [g for g in Xi if g >= 3]
                cand_g = [g for g in Xi if g < 3]
                if rem:
                    cand_g.append(max(rem))
            else:
                cand_g = Xi
            for g in cand_g:
                lhs_set = [h for h in Xi if h != g]
                for j in range(3):
                    if j == i:
                        continue
                    Xj = bundles[j]
                    coeffs = {}
                    for h in lhs_set:
                        coeffs[vmap[(i, h)]] = coeffs.get(vmap[(i, h)], 0) + 1
                    for h in Xj:
                        coeffs[vmap[(i, h)]] = coeffs.get(vmap[(i, h)], 0) - 1
                    branches.append([LinIneq(coeffs, True, f"bad_{idx}_i{i}_g{g}_j{j}")])
        disjs.append((f"bad_{idx}", branches))

    return units, disjs


def exact_farkas_homogeneous(ineqs: list[LinIneq], dim: int) -> list[Fraction]:
    """
    Given an infeasible list of homogeneous inequalities a_r^T x >= 0 (or > 0),
    find exact rational lambdas >= 0 such that sum_r lambda_r a_r == 0 and sum_{strict} lambda_r == 1.
    Uses exact Fraction Phase-I Simplex!
    """
    n = len(ineqs)
    strict_idx = [r for r, inq in enumerate(ineqs) if inq.strict]
    assert strict_idx, "Homogeneous system without strict inequalities is always satisfied by x=0!"

    # Build equality system M * lam = rhs, lam >= 0:
    # Rows 0..dim-1: sum_r a_{r,v} * lam_r = 0
    # Row dim: sum_{r in strict_idx} lam_r = 1
    rows = dim + 1
    M = [[Fraction(0) for _ in range(n)] for _ in range(rows)]
    rhs = [Fraction(0)] * rows
    for r, inq in enumerate(ineqs):
        for v, c in inq.coeffs.items():
            M[v][r] = Fraction(c)
    for r in strict_idx:
        M[dim][r] = Fraction(1)
    rhs[dim] = Fraction(1)

    # Phase-I Simplex with artificial variables a_0 .. a_{rows-1} (with sign adjustment if rhs<0, here rhs>=0!)
    # Variables: [lam_0..lam_{n-1}, art_0..art_{rows-1}], total cols = n + rows
    tot_cols = n + rows
    # Tableau has rows + 1 rows (last row is objective: minimize sum(art), i.e., maximize -sum(art))
    tab = []
    for i in range(rows):
        row = M[i][:] + [Fraction(1 if j == i else 0) for j in range(rows)] + [rhs[i]]
        tab.append(row)
    basis = [n + i for i in range(rows)]

    # Objective row: minimize sum(art_i) => obj = -sum(art_i) => in maximization form, z - sum(art) = 0?
    # Keep reduced costs row c_j for minimizing sum(art_i):
    # Originally cost is 0 on lam, 1 on art. After eliminating basic art variables, row_obj = -sum_{i=0..rows-1} tab[i]
    obj = [Fraction(0)] * (tot_cols + 1)
    for i in range(rows):
        for j in range(tot_cols + 1):
            obj[j] -= tab[i][j]
    tab.append(obj)

    # Pivot using Bland's rule (exact Fractions -> guaranteed termination, zero cycling!)
    while True:
        # Find entering variable with obj[j] < 0 (smallest index j)
        enter = None
        for j in range(tot_cols):
            if tab[rows][j] < 0:
                enter = j
                break
        if enter is None:
            break
        # Ratio test
        leave_row = None
        best_ratio = None
        for i in range(rows):
            if tab[i][enter] > 0:
                ratio = tab[i][tot_cols] / tab[i][enter]
                if leave_row is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave_row]):
                    leave_row = i
                    best_ratio = ratio
        assert leave_row is not None, "Unbounded Phase-I LP?! Impossible since artificials >= 0"
        # Pivot (leave_row, enter)
        piv = tab[leave_row][enter]
        for j in range(tot_cols + 1):
            tab[leave_row][j] /= piv
        for i in range(rows + 1):
            if i == leave_row or tab[i][enter] == 0:
                continue
            fac = tab[i][enter]
            for j in range(tot_cols + 1):
                tab[i][j] -= fac * tab[leave_row][j]
        basis[leave_row] = enter

    # If any artificial variable remains nonzero in basis, assert!
    assert tab[rows][tot_cols] == 0, f"Farkas Phase-I failed! min sum(art) = {-tab[rows][tot_cols]}"
    lam = [Fraction(0)] * n
    for i in range(rows):
        if basis[i] < n:
            lam[basis[i]] = tab[i][tot_cols]
    # Verify Farkas identity immediately!
    for v in range(dim):
        s_v = sum(lam[r] * Fraction(ineqs[r].coeffs.get(v, 0)) for r in range(n))
        assert s_v == 0, f"Var {v} sum != 0: {s_v}"
    assert sum(lam[r] for r in strict_idx) == 1
    assert all(x >= 0 for x in lam)
    return lam


def build_farkas_tree(m: int, core_allocs: list[tuple[int, ...]]):
    t0 = time.perf_counter()
    dim = 3 * m
    flat_vars = [z3.Real(f"x_{k}") for k in range(dim)]
    units, disjs = build_alt_clauses(m, core_allocs)

    # Pre-build Z3 expressions for fast IIS/SAT checks
    unit_z3 = [u.to_z3(flat_vars) for u in units]
    disj_z3 = [
        (name, branches, [[inq.to_z3(flat_vars) for inq in br] for br in branches])
        for name, branches in disjs
    ]

    leaf_count = 0
    node_count = 0

    def solve_node(active_ineqs: list[LinIneq], active_z3: list, remaining_disjs: list):
        nonlocal leaf_count, node_count
        node_count += 1
        # Check if active_ineqs alone is feasible
        s = z3.SolverFor("QF_LRA")
        s.set("arith.solver", 2)
        s.add(active_z3)
        res = s.check()
        if res == z3.unsat:
            # Extract minimal IIS among active_ineqs!
            s2 = z3.SolverFor("QF_LRA")
            s2.set("arith.solver", 2)
            trks = {}
            for idx, zexpr in enumerate(active_z3):
                p = z3.Bool(f"p_{idx}")
                trks[p] = idx
                s2.assert_and_track(zexpr, p)
            assert s2.check() == z3.unsat
            iis_idx = sorted(trks[p] for p in s2.unsat_core())
            iis_ineqs = [active_ineqs[i] for i in iis_idx]
            lam = exact_farkas_homogeneous(iis_ineqs, dim)
            leaf_count += 1
            if leaf_count % 50 == 0:
                print(f"  leaves={leaf_count}, nodes={node_count}, elapsed={time.perf_counter()-t0:.2f}s", flush=True)
            return {
                "type": "leaf",
                "iis": [
                    {"coeffs": inq.coeffs, "strict": inq.strict, "desc": inq.desc, "lambda": str(lam[k])}
                    for k, inq in enumerate(iis_ineqs)
                    if lam[k] > 0
                ],
            }

        assert res == z3.sat
        # Evaluate remaining_disjs on s.model(), and also prune branches contradicted by active_ineqs!
        mdl = s.model()
        # Extract model values as Fraction for fast evaluation
        x_val = []
        for v in flat_vars:
            val = mdl.eval(v, model_completion=True)
            x_val.append(val.as_fraction() if isinstance(val, z3.RatNumRef) else Fraction(str(val)))

        def holds_on_model(inq: LinIneq):
            val = sum(c * x_val[k] for k, c in inq.coeffs.items())
            return (val > 0) if inq.strict else (val >= 0)

        unsat_disjs = []
        for d in remaining_disjs:
            name, branches, z3_branches = d
            if not any(all(holds_on_model(inq) for inq in br) for br in branches):
                unsat_disjs.append(d)

        assert unsat_disjs, "Model satisfied ALL remaining disjunctions — not UNSAT?!"

        # Heuristic: pick disjunction with fewest branches (tiebreak: fewest literals / lex first)
        best_d = min(unsat_disjs, key=lambda d: (len(d[1]), sum(len(br) for br in d[1])))
        name, branches, z3_branches = best_d
        next_rem = [d for d in remaining_disjs if d[0] != name]

        children = []
        for br, zbr in zip(branches, z3_branches):
            ch = solve_node(active_ineqs + br, active_z3 + zbr, next_rem)
            children.append({
                "branch": [{"coeffs": inq.coeffs, "strict": inq.strict, "desc": inq.desc} for inq in br],
                "node": ch,
            })
        return {"type": "split", "clause": name, "children": children}

    # Note: we can first ask Z3 for a tighter initial disjunction subset using assert_and_track?
    # Actually we ALREADY minimized core_allocs! Still, let's check which of the 12+3+62 disjs Z3 actually needs!
    tree = solve_node(units, unit_z3, disj_z3)
    print(f"Farkas tree built in {time.perf_counter()-t0:.2f}s: nodes={node_count}, leaves={leaf_count}", flush=True)
    return tree


def verify_farkas_tree_zero_trust(m: int, core_allocs: list[tuple[int, ...]], tree: dict) -> tuple[int, int]:
    """
    Verify the Farkas certificate using ONLY fractions.Fraction and the raw clause definitions (ZERO SMT solver!).
    Returns (num_nodes, num_leaves).
    """
    dim = 3 * m
    units, disjs = build_alt_clauses(m, core_allocs)

    def ineq_key(inq: LinIneq):
        return (tuple(sorted(inq.coeffs.items())), inq.strict)

    def dict_key(d: dict):
        return (tuple(sorted((int(k), int(v)) for k, v in d["coeffs"].items())), bool(d["strict"]))

    unit_keys = {ineq_key(u) for u in units}
    disj_map = {}
    for name, branches in disjs:
        disj_map[name] = [
            frozenset(ineq_key(inq) for inq in br)
            for br in branches
        ]

    nodes = 0
    leaves = 0

    def check_node(node: dict, avail_keys: set, avail_disjs: set):
        nonlocal nodes, leaves
        nodes += 1
        if node["type"] == "leaf":
            leaves += 1
            iis = node["iis"]
            assert iis, "Empty IIS!"
            sum_coeffs = [Fraction(0)] * dim
            has_strict_pos = False
            for item in iis:
                key = dict_key(item)
                assert key in avail_keys, f"Leaf used unavailable inequality: {item}"
                lam = Fraction(item["lambda"])
                assert lam > 0, f"Non-positive lambda: {lam}"
                if item["strict"]:
                    has_strict_pos = True
                for k_str, v in item["coeffs"].items():
                    sum_coeffs[int(k_str)] += lam * Fraction(v)
            assert has_strict_pos, "Homogeneous Farkas leaf has no strictly positive inequality with lambda > 0!"
            assert all(c == 0 for c in sum_coeffs), f"Nonzero linear combination: {sum_coeffs}"
            return

        assert node["type"] == "split"
        cname = node["clause"]
        assert cname in avail_disjs, f"Clause {cname} not available!"
        expected_branches = disj_map[cname]
        children = node["children"]
        assert len(children) == len(expected_branches), f"Branch count mismatch for {cname}"
        # Verify exact match of branches (in order)
        for ch, exp_br in zip(children, expected_branches):
            actual_br = frozenset(dict_key(it) for it in ch["branch"])
            assert actual_br == exp_br, f"Branch mismatch in {cname}: {actual_br} != {exp_br}"
            check_node(ch["node"], avail_keys | actual_br, avail_disjs - {cname})

    check_node(tree, unit_keys, set(disj_map.keys()))
    return nodes, leaves


if __name__ == "__main__":
    in_path = sys.argv[1]
    out_path = sys.argv[2]
    with open(in_path) as f:
        d = json.load(f)
    m = d["m"]
    core = [tuple(a) for a in (d.get("core") or d.get("clauses"))]
    tree = build_farkas_tree(m, core)
    n_nodes, n_leaves = verify_farkas_tree_zero_trust(m, core, tree)
    print(f"ZERO-TRUST FARKAS VERIFIED: {n_nodes} nodes, {n_leaves} leaves!")
    with open(out_path, "w") as f:
        json.dump({"m": m, "nodes": n_nodes, "leaves": n_leaves, "tree": tree}, f)
