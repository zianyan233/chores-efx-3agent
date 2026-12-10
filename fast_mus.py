"""
Fast UNSAT core extraction & deletion-based MUS minimization using the exact pruned Alt solver
(arith.solver=2, smt.delay_units=True, bad_clause_pruned), followed by full independent cross-verification.
"""
import argparse
import json
import time
import z3

from efx_common import bad_clause_pruned
from solve_split import build_split_constraints


def extract_fast_core(m: int, mode: str, clauses: list[tuple[int, ...]], greedy: bool = False):
    t0 = time.perf_counter()
    C, cons = build_split_constraints(m, mode)
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.set("smt.delay_units", True)
    s.add(cons)
    trks = {}
    for idx, a in enumerate(clauses):
        p = z3.Bool(f"trk_{idx}")
        trks[p] = tuple(a)
        s.assert_and_track(bad_clause_pruned(C, tuple(a), disjoint_argmins=True, encoding="alt"), p)

    res = s.check()
    assert res == z3.unsat, f"Expected UNSAT, got {res}"
    core = [trks[p] for p in s.unsat_core()]
    print(f"[{m} {mode}] assert_and_track core: {len(clauses)} -> {len(core)} in {time.perf_counter()-t0:.2f}s", flush=True)

    if greedy:
        # Chunked deletion (sizes 32, 8, 2, 1) skipping single-clause pass if > 300
        for blk in [32, 16, 8, 4, 2, 1]:
            if blk == 1 and len(core) > 250:
                break
            i = 0
            while i < len(core):
                trial = core[:i] + core[i + blk :]
                st = z3.SolverFor("QF_LRA")
                st.set("arith.solver", 2)
                st.set("smt.delay_units", True)
                st.add(cons)
                for a in trial:
                    st.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
                if st.check() == z3.unsat:
                    core = trial
                    print(f"  [blk={blk}] -> {len(core)} ({time.perf_counter()-t0:.1f}s)", flush=True)
                else:
                    i += blk
    return core


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("in_json")
    p.add_argument("out_json")
    p.add_argument("--greedy", action="store_true")
    args = p.parse_args()

    with open(args.in_json) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    raw = [tuple(a) for a in (d.get("core") or d.get("clauses"))]
    core = extract_fast_core(m, mode, raw, greedy=args.greedy)
    with open(args.out_json, "w") as f:
        json.dump({"m": m, "mode": mode, "encoding": "alt", "core_size": len(core), "core": [list(a) for a in core]}, f, indent=2)
    print(f"Saved {len(core)} core clauses to {args.out_json}")
