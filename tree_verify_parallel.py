"""
Parallel Adaptive / Depth-Fixed Tree Verifier:
1. Splits the canonical domain into K = 2^depth disjoint leaves using tautological splits.
   (Wait: skips any leaf whose canonical constraints + path alone are SAT-empty!)
2. For each live leaf IN PARALLEL:
   a) Solves in Alt+pruned (Z3 arith=2, delay_units=True) and extracts minimal leaf core A_leaf via assert_and_track!
   b) Verifies (path, A_leaf) in Encoding 1 (Zhang: unit row sums, lex-increasing cols, unpruned Bad_a j!=i) with Z3!
   c) Verifies (path, A_leaf) in Encoding 2 (Alt: pos row sums, lex-decreasing cols, unpruned Bad_a include_self=True) with Z3!
   d) Verifies BOTH SMT2 formulas in cvc5 with --produce-proofs --check-proofs!
3. If any leaf's initial Alt+pruned check exceeds sub_timeout_ms, splits that leaf recursively by 1-2 more predicates!
"""
import argparse
import itertools
import json
import multiprocessing as mp
import time
import cvc5
import z3

from efx_common import bad_clause_pruned, bad_clause_z3
from tree_verify import build_base_formula, build_split_predicates


def verify_single_leaf_job(job):
    m, mode, src_enc, clauses, path, sub_timeout_ms, max_depth, run_cvc5, check_proofs = job
    preds = build_split_predicates(m)

    def run_leaf_or_split(cur_path):
        C_a, cons_a = build_base_formula(m, mode, "alt")
        for pid, side in cur_path:
            p_expr, np_expr = preds[pid][1](C_a, "alt")
            cons_a.append(p_expr if side == 0 else np_expr)

        # Quick check if branch itself is infeasible
        sb = z3.SolverFor("QF_LRA")
        sb.set("arith.solver", 2)
        sb.add(cons_a)
        if sb.check() == z3.unsat:
            return [(cur_path, [], {"branch_unsat": True})]

        # Try solving with timeout unless already at max_depth
        if len(cur_path) < max_depth:
            s_try = z3.SolverFor("QF_LRA")
            s_try.set("arith.solver", 2)
            s_try.set("smt.delay_units", True)
            s_try.set("timeout", sub_timeout_ms)
            s_try.add(cons_a)
            for a in clauses:
                s_try.add(bad_clause_pruned(C_a, tuple(a), disjoint_argmins=True, encoding="alt"))
            if s_try.check() != z3.unsat:
                # Split on next live predicate!
                used = {pid for pid, _ in cur_path}
                chosen = None
                for pid in range(len(preds)):
                    if pid in used:
                        continue
                    pe, npe = preds[pid][1](C_a, "alt")
                    s0 = z3.SolverFor("QF_LRA"); s0.add(cons_a); s0.add(pe)
                    s1 = z3.SolverFor("QF_LRA"); s1.add(cons_a); s1.add(npe)
                    if s0.check() == z3.sat and s1.check() == z3.sat:
                        chosen = pid
                        break
                if chosen is not None:
                    out = []
                    out.extend(run_leaf_or_split(cur_path + [(chosen, 0)]))
                    out.extend(run_leaf_or_split(cur_path + [(chosen, 1)]))
                    return out

        # Extract leaf core via assert_and_track!
        t0 = time.perf_counter()
        st = z3.SolverFor("QF_LRA")
        st.set("arith.solver", 2)
        st.set("smt.delay_units", True)
        st.add(cons_a)
        trks = {}
        for idx, a in enumerate(clauses):
            p = z3.Bool(f"t_{idx}")
            trks[p] = tuple(a)
            st.assert_and_track(bad_clause_pruned(C_a, tuple(a), disjoint_argmins=True, encoding="alt"), p)
        rz = st.check()
        assert rz == z3.unsat, f"Leaf {cur_path} failed: {rz}"
        leaf_core = [trks[p] for p in st.unsat_core()]
        dt_core = time.perf_counter() - t0

        info = {"core_extract_s": round(dt_core, 2)}
        # Independent check in Encoding 1 (Zhang) and Encoding 2 (Alt + self) in Z3 and cvc5
        for enc, inc_self in [("zhang", False), ("alt", True)]:
            C, cons = build_base_formula(m, mode, enc)
            for pid, side in cur_path:
                pe, npe = preds[pid][1](C, enc)
                cons.append(pe if side == 0 else npe)
            sz = z3.SolverFor("QF_LRA")
            sz.set("arith.solver", 2)
            sz.set("smt.delay_units", True)
            sz.add(cons)
            rev = (src_enc != enc)
            for a in leaf_core:
                aa = tuple(a[:3]) + tuple(reversed(a[3:])) if rev else tuple(a)
                sz.add(bad_clause_z3(C, aa, include_self=inc_self))
            tz0 = time.perf_counter()
            rz2 = sz.check()
            assert rz2 == z3.unsat, f"Z3 {enc} failed at {cur_path}: {rz2}"
            info[f"z3_{enc}"] = round(time.perf_counter() - tz0, 2)

            if run_cvc5:
                smt2 = "(set-logic QF_LRA)\n" + sz.to_smt2()
                tc0 = time.perf_counter()
                tm = cvc5.TermManager()
                slv = cvc5.Solver(tm)
                slv.setOption("produce-models", "false")
                if check_proofs:
                    slv.setOption("produce-proofs", "true")
                    slv.setOption("check-proofs", "true")
                parser = cvc5.InputParser(slv)
                parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, smt2, f"leaf_{enc}.smt2")
                sm = parser.getSymbolManager()
                while True:
                    cmd = parser.nextCommand()
                    if cmd.isNull():
                        break
                    cmd.invoke(slv, sm)
                rc = slv.checkSat()
                assert rc.isUnsat(), f"cvc5 {enc} failed at {cur_path}: {rc}"
                info[f"cvc5_{enc}"] = round(time.perf_counter() - tc0, 2)

        return [(cur_path, [list(a) for a in leaf_core], info)]

    return run_leaf_or_split(path)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("json_file")
    p.add_argument("--init-depth", type=int, default=4)
    p.add_argument("--max-depth", type=int, default=6)
    p.add_argument("--sub-timeout-ms", type=int, default=20000)
    p.add_argument("--cvc5", action="store_true")
    p.add_argument("--no-check-proofs", action="store_true")
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--save", default=None)
    args = p.parse_args()

    with open(args.json_file) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    src_enc = d.get("encoding", "alt")
    clauses = d.get("core") or d.get("clauses")

    # Build initial live paths of depth init_depth (pruning dead branches up front!)
    preds = build_split_predicates(m)
    C0, cons0 = build_base_formula(m, mode, "alt")

    live_paths = [[]]
    for depth in range(args.init_depth):
        next_paths = []
        for path in live_paths:
            # Find first live predicate
            C_a, cons_a = build_base_formula(m, mode, "alt")
            for pid, side in path:
                pe, npe = preds[pid][1](C_a, "alt")
                cons_a.append(pe if side == 0 else npe)
            used = {pid for pid, _ in path}
            chosen = None
            for pid in range(len(preds)):
                if pid in used:
                    continue
                pe, npe = preds[pid][1](C_a, "alt")
                s0 = z3.SolverFor("QF_LRA"); s0.add(cons_a); s0.add(pe)
                s1 = z3.SolverFor("QF_LRA"); s1.add(cons_a); s1.add(npe)
                if s0.check() == z3.sat and s1.check() == z3.sat:
                    chosen = pid
                    break
            if chosen is None:
                next_paths.append(path)
            else:
                next_paths.append(path + [(chosen, 0)])
                next_paths.append(path + [(chosen, 1)])
        live_paths = next_paths

    print(f"Dispatching {len(live_paths)} live initial branches for {args.json_file} ({len(clauses)} clauses) across {args.workers} workers...", flush=True)
    t0 = time.perf_counter()
    jobs = [
        (m, mode, src_enc, clauses, path, args.sub_timeout_ms, args.max_depth, args.cvc5, not args.no_check_proofs)
        for path in live_paths
    ]
    all_leaves = []
    with mp.Pool(args.workers) as pool:
        for res_list in pool.imap_unordered(verify_single_leaf_job, jobs):
            for lpath, lcore, info in res_list:
                print(f"  VERIFIED leaf {lpath} (core={len(lcore)}): {info}", flush=True)
                all_leaves.append({"path": lpath, "core_size": len(lcore), "core": lcore, "info": info})

    print(f"COMPLETE: {len(all_leaves)} leaves verified in {time.perf_counter()-t0:.2f}s!", flush=True)
    if args.save:
        with open(args.save, "w") as f:
            json.dump({"m": m, "mode": mode, "src_enc": src_enc, "total_leaves": len(all_leaves), "leaves": all_leaves}, f)
