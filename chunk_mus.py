import json
import sys
import time
import z3
from efx_common import bad_clause_pruned, build_canonical_constraints


def is_unsat(m, mode, clauses, encoding="alt", arith_solver=2):
    if mode == "full":
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=encoding, agent_diag_sort=True)
    elif mode == "unique":
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=encoding, agent_diag_sort=True)
        for i in range(3):
            for g in range(m):
                if g != i:
                    cons.append(C[i][i] < C[i][g])
    elif mode in ("tie_2", "tie_3plus"):
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=encoding, agent_diag_sort=False)
        cons += [C[0][m - 1] == C[0][0], C[1][1] < C[1][m - 1], C[2][2] < C[2][m - 1]]
        if mode == "tie_2":
            cons.append(C[0][m - 2] > C[0][0])
            for g in range(3, m - 2):
                cons.append(C[0][0] < C[0][g])
        else:
            cons += [C[0][m - 2] == C[0][0], C[1][1] < C[1][m - 2], C[2][2] < C[2][m - 2]]
    else:
        raise ValueError(mode)

    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", arith_solver)
    s.set("smt.delay_units", True)
    s.add(cons)
    for a in clauses:
        s.add(bad_clause_pruned(C, tuple(a), disjoint_argmins=True, encoding=encoding))
    return s.check() == z3.unsat


def chunk_mus(m, mode, clauses):
    t0 = time.perf_counter()
    # First Z3 unsat_core pass
    if mode == "full":
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding="alt", agent_diag_sort=True)
    else:
        raise ValueError("Use verify_cores.minimize_core_z3 for split modes")
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.add(cons)
    trks = {}
    for idx, a in enumerate(clauses):
        p = z3.Bool(f"k_{idx}")
        trks[p] = tuple(a)
        s.assert_and_track(bad_clause_pruned(C, tuple(a), disjoint_argmins=True, encoding="alt"), p)
    assert s.check() == z3.unsat
    cur = [trks[p] for p in s.unsat_core()]
    print(f"Initial assert_and_track core: {len(clauses)} -> {len(cur)} in {time.perf_counter()-t0:.2f}s", flush=True)

    for blk in [32, 16, 8, 4, 2, 1]:
        if blk == 1 and len(cur) > 250:
            print(f"Skipping blk=1 (cur={len(cur)} > 250) to keep quick", flush=True)
            break
        i = 0
        while i < len(cur):
            trial = cur[:i] + cur[i + blk :]
            if is_unsat(m, mode, trial):
                cur = trial
                print(f"  [blk={blk}] shrunk -> {len(cur)} ({time.perf_counter()-t0:.1f}s)", flush=True)
            else:
                i += blk
    return cur


if __name__ == "__main__":
    in_path = sys.argv[1]
    out_path = sys.argv[2]
    with open(in_path) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    raw = [tuple(a) for a in (d.get("core") or d.get("clauses"))]
    core = chunk_mus(m, mode, raw)
    with open(out_path, "w") as f:
        json.dump({"m": m, "mode": mode, "encoding": "alt", "core_size": len(core), "core": [list(a) for a in core]}, f, indent=2)
    print(f"Saved {len(core)}-clause core to {out_path}")
