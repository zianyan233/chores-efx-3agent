import multiprocessing as mp
import time
import z3
from efx_common import (
    bad_clause_pruned,
    build_canonical_constraints,
    find_efx_for_matrix,
    model_to_fractions_safe,
)


def clause_lit_weight(a, disjoint_argmins=True):
    bundles = ([], [], [])
    for g, o in enumerate(a):
        bundles[o].append(g)
    w = 0
    for i in range(3):
        Xi = bundles[i]
        if len(Xi) <= 1:
            continue
        if disjoint_argmins and i in Xi:
            w += 2
        elif i == 0:
            rem = [g for g in Xi if g >= 3]
            cands = len([g for g in Xi if g < 3]) + (1 if rem else 0)
            w += 2 * cands
        else:
            w += 2 * len(Xi)
    return w


def run_cfg(name, top_k=2, prefer_fewest_lits=False, phase_sel=None, delay_units=False, c0_only_sort=False, logic="QF_LRA", arith=2):
    t0 = time.perf_counter()
    C, cons = build_canonical_constraints(8, disjoint_argmins=True, encoding="alt", agent_diag_sort=True)
    if c0_only_sort:
        # Rebuild without full lex disjunctions: only C[0][3] >= C[0][4] >= ... >= C[0][7]
        C = [[z3.Real(f"c_{i}_{g}") for g in range(8)] for i in range(3)]
        cons = [C[i][g] >= 0 for i in range(3) for g in range(8)]
        for i in range(3):
            cons.append(z3.Sum(C[i]) > 0)
            for g in range(8):
                if g != i:
                    cons.append(C[i][i] <= C[i][g])
        for p in range(3):
            for q in range(p + 1, 3):
                for g in range(8):
                    if g == p: cons.append(C[q][q] < C[q][p])
                    elif g == q: cons.append(C[p][p] < C[p][q])
                    else: cons.append(z3.Or(C[p][p] < C[p][g], C[q][q] < C[q][g]))
        cons += [C[0][0] <= C[1][1], C[1][1] <= C[2][2]]
        for g in range(3, 7):
            cons.append(C[0][g] >= C[0][g + 1])

    s = z3.SolverFor(logic) if logic else z3.Solver()
    if arith is not None:
        s.set("arith.solver", arith)
    if phase_sel is not None:
        s.set("smt.phase_selection", phase_sel)
    if delay_units:
        s.set("smt.delay_units", True)
    s.add(cons)

    added = set()
    iters = 0
    while True:
        res = s.check()
        if res == z3.unsat:
            dt = time.perf_counter() - t0
            print(f"[{name}] UNSAT in {iters} iters, {len(added)} clauses, {dt:.3f}s", flush=True)
            return name, len(added), dt
        assert res == z3.sat
        mat = model_to_fractions_safe(s.model(), C)
        pool, _, _ = find_efx_for_matrix(mat, max_k=128)
        fresh = [a for a in pool if a not in added]
        if prefer_fewest_lits:
            # Sort by lit weight ascending, preserving slack order as tiebreak
            fresh.sort(key=lambda a: clause_lit_weight(a))
        chosen = fresh[:top_k]
        for a in chosen:
            added.add(a)
            s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
        iters += 1
        if time.perf_counter() - t0 > 180:
            print(f"[{name}] TIMEOUT at {len(added)} clauses", flush=True)
            return name, len(added), 180.0


def run_wrapper(item):
    n, kw = item
    return run_cfg(n, **kw)


if __name__ == "__main__":
    cfgs = [
        ("baseline_k2", dict(top_k=2, prefer_fewest_lits=False)),
        ("fewest_lits_k2", dict(top_k=2, prefer_fewest_lits=True)),
        ("fewest_lits_k1", dict(top_k=1, prefer_fewest_lits=True)),
        ("c0_only_sort_k2", dict(top_k=2, prefer_fewest_lits=True, c0_only_sort=True)),
        ("phase5_k2", dict(top_k=2, prefer_fewest_lits=True, phase_sel=5)),
        ("delay_units_k2", dict(top_k=2, prefer_fewest_lits=True, delay_units=True)),
    ]
    with mp.Pool(6) as pool:
        res = pool.map(run_wrapper, cfgs)
    for r in res:
        print("SUMMARY:", r)
