import multiprocessing as mp
import time
import z3
from efx_common import (
    bad_clause_pruned,
    build_canonical_constraints,
    find_efx_for_matrix,
    model_to_fractions_safe,
)


def solve_case(case_id: int, m: int = 8, timeout_s: float = 120.0):
    t0 = time.perf_counter()
    C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding="alt", agent_diag_sort=True)
    if case_id == 0:
        cons += [C[0][0] == 0, C[1][1] == 0, C[2][2] == 0]
    elif case_id == 1:
        cons += [C[0][0] == 0, C[1][1] == 0, C[2][2] > 0]
    elif case_id == 2:
        cons += [C[0][0] == 0, C[1][1] > 0]
    elif case_id == 3:
        cons += [C[0][0] > 0]

    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.add(cons)

    added = set()
    iters = 0
    while time.perf_counter() - t0 < timeout_s:
        res = s.check()
        if res == z3.unsat:
            dt = time.perf_counter() - t0
            print(f"[m={m} case={case_id}] UNSAT in {iters} iters, {len(added)} clauses, {dt:.3f}s", flush=True)
            return case_id, "unsat", len(added), dt
        assert res == z3.sat, res
        mat = model_to_fractions_safe(s.model(), C)
        pool, _, _ = find_efx_for_matrix(mat, max_k=32)
        fresh = [a for a in pool if a not in added]
        if not fresh:
            print(f"[m={m} case={case_id}] COUNTEREXAMPLE?!", flush=True)
            return case_id, "sat", len(added), time.perf_counter() - t0
        # Pick top 2 diverse
        chosen = [fresh[0]]
        occ0 = tuple(sorted([fresh[0].count(0), fresh[0].count(1), fresh[0].count(2)]))
        for a in fresh[1:]:
            if tuple(sorted([a.count(0), a.count(1), a.count(2)])) != occ0:
                chosen.append(a)
                break
        if len(chosen) < 2 and len(fresh) > 1:
            chosen.append(fresh[1])
        for a in chosen:
            added.add(a)
            s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
        iters += 1
    print(f"[m={m} case={case_id}] TIMEOUT at {len(added)} clauses", flush=True)
    return case_id, "timeout", len(added), time.perf_counter() - t0


if __name__ == "__main__":
    with mp.Pool(4) as pool:
        results = pool.starmap(solve_case, [(i, 8, 120.0) for i in range(4)])
    print("Results:", results)
