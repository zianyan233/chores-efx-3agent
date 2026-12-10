"""
Fast front-to-back chunk deletion MUS minimizer using exact fast solver settings
(no assert_and_track overhead!).
"""
import json
import sys
import time
import z3

from efx_common import bad_clause_pruned
from solve_split import build_split_constraints


def check_unsat(m, mode, clauses):
    C, cons = build_split_constraints(m, mode)
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.set("smt.delay_units", True)
    s.add(cons)
    for a in clauses:
        s.add(bad_clause_pruned(C, tuple(a), disjoint_argmins=True, encoding="alt"))
    return s.check() == z3.unsat


def shrink(m, mode, clauses, blk_sizes=(512, 256, 128, 64, 32)):
    t0 = time.perf_counter()
    cur = list(clauses)
    assert check_unsat(m, mode, cur), "Initial set not UNSAT!"
    print(f"[{m} {mode}] Initial UNSAT verified in {time.perf_counter()-t0:.1f}s ({len(cur)} clauses)", flush=True)
    for blk in blk_sizes:
        if blk >= len(cur):
            continue
        i = 0
        while i < len(cur):
            trial = cur[:i] + cur[i + blk :]
            if check_unsat(m, mode, trial):
                cur = trial
                print(f"  [blk={blk}] shrunk -> {len(cur)} ({time.perf_counter()-t0:.1f}s)", flush=True)
            else:
                i += blk
    return cur


if __name__ == "__main__":
    in_p, out_p = sys.argv[1], sys.argv[2]
    with open(in_p) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    raw = d.get("core") or d.get("clauses")
    core = shrink(m, mode, raw)
    with open(out_p, "w") as f:
        json.dump({"m": m, "mode": mode, "encoding": "alt", "core_size": len(core), "core": core}, f, indent=2)
    print(f"Saved {len(core)} clauses to {out_p}", flush=True)
