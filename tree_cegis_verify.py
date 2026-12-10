"""
Adaptive Tree-CEGIS + Dual-Encoding Z3 & cvc5 (--check-proofs) Prover/Verifier.
Instead of dumping 3,088 global clauses into cold leaves, runs fresh fast CEGIS
inside each leaf sub-domain (splitting adaptively if CEGIS takes > cegis_timeout_s),
extracting a tiny leaf core (typically ~100-350 clauses!) and cross-verifying EVERY leaf
in BOTH Zhang & Alt encodings and BOTH Z3 & cvc5 (--produce-proofs --check-proofs).
"""
import argparse
import json
import multiprocessing as mp
import os
import time
import cvc5
import z3

from efx_common import (
    bad_clause_pruned,
    bad_clause_z3,
    decode_alloc,
    find_efx_for_matrix,
    is_efx_exact,
    model_to_fractions_safe,
)
from solve_split import clause_lit_weight
from tree_verify import build_base_formula, build_split_predicates


def solve_leaf_cegis(m: int, mode: str, path: list[tuple[int, int]], cegis_timeout_s: float, seed_clauses: list[tuple[int, ...]] | None = None):
    """Run incremental CEGIS on `path` in Alt+pruned (optionally warm-started with parent clauses). Returns (status, clauses_list, elapsed)."""
    t0 = time.perf_counter()
    preds = build_split_predicates(m)
    C, cons = build_base_formula(m, mode, "alt")
    for pid, side in path:
        pe, npe = preds[pid][1](C, "alt")
        cons.append(pe if side == 0 else npe)

    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.set("smt.delay_units", True)
    s.add(cons)

    added_set = set()
    added_list = []
    if seed_clauses:
        for a in seed_clauses:
            if a not in added_set:
                added_set.add(a)
                added_list.append(a)
                s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))

    while time.perf_counter() - t0 < cegis_timeout_s:
        rem_ms = max(500, int((cegis_timeout_s - (time.perf_counter() - t0)) * 1000))
        s.set("timeout", rem_ms)
        res = s.check()
        if res == z3.unsat:
            return "unsat", added_list, time.perf_counter() - t0
        if res == z3.unknown:
            return "timeout", added_list, time.perf_counter() - t0
        mat = model_to_fractions_safe(s.model(), C)
        pool, _, _ = find_efx_for_matrix(mat, max_k=128)
        if not pool:
            for code in range(3**m):
                a = decode_alloc(code, m)
                if is_efx_exact(mat, a):
                    pool = [a]
                    break
            if not pool:
                return "counterexample", [[str(x) for x in r] for r in mat], time.perf_counter() - t0
        fresh = [a for a in pool if a not in added_set]
        fresh.sort(key=clause_lit_weight)
        for a in fresh[:2]:
            added_set.add(a)
            added_list.append(a)
            s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
    return "timeout", added_list, time.perf_counter() - t0


def shrink_leaf_core(m: int, mode: str, path: list[tuple[int, int]], clauses: list[tuple[int, ...]]):
    if not clauses:
        return []
    preds = build_split_predicates(m)
    C, cons = build_base_formula(m, mode, "alt")
    for pid, side in path:
        pe, npe = preds[pid][1](C, "alt")
        cons.append(pe if side == 0 else npe)
    st = z3.SolverFor("QF_LRA")
    st.set("arith.solver", 2)
    st.set("smt.delay_units", True)
    st.add(cons)
    trks = {}
    for idx, a in enumerate(clauses):
        p = z3.Bool(f"t_{idx}")
        trks[p] = a
        st.assert_and_track(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"), p)
    assert st.check() == z3.unsat
    return [trks[p] for p in st.unsat_core()]


def cross_verify_leaf(m: int, mode: str, path: list[tuple[int, int]], leaf_core: list[tuple[int, ...]], run_cvc5: bool, check_proofs: bool):
    preds = build_split_predicates(m)
    info = {}
    for enc, inc_self in [("zhang", False), ("alt", True)]:
        C, cons = build_base_formula(m, mode, enc)
        for pid, side in path:
            pe, npe = preds[pid][1](C, enc)
            cons.append(pe if side == 0 else npe)
        sz = z3.SolverFor("QF_LRA")
        sz.set("arith.solver", 2)
        sz.set("smt.delay_units", True)
        sz.add(cons)
        rev = (enc != "alt")
        for a in leaf_core:
            aa = tuple(a[:3]) + tuple(reversed(a[3:])) if rev else tuple(a)
            sz.add(bad_clause_z3(C, aa, include_self=inc_self))
        tz0 = time.perf_counter()
        rz = sz.check()
        assert rz == z3.unsat, f"Z3 {enc} failed at {path}: {rz}"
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
            assert rc.isUnsat(), f"cvc5 {enc} failed at {path}: {rc}"
            info[f"cvc5_{enc}"] = round(time.perf_counter() - tc0, 2)
    return info


def worker_solve_only(job):
    """Phase 1: solve leaf via CEGIS (splitting adaptively with warm-start if > cegis_timeout_s) and extract core."""
    m, mode, path, cegis_timeout_s, max_depth = job
    preds = build_split_predicates(m)

    def rec(cur_path, seed_cl):
        # Check branch satisfiability first
        C_a, cons_a = build_base_formula(m, mode, "alt")
        for pid, side in cur_path:
            pe, npe = preds[pid][1](C_a, "alt")
            cons_a.append(pe if side == 0 else npe)
        sb = z3.SolverFor("QF_LRA")
        sb.set("arith.solver", 2)
        sb.add(cons_a)
        if sb.check() == z3.unsat:
            return [(cur_path, [], 0.0, 0)]

        tout = cegis_timeout_s if len(cur_path) < max_depth else max(cegis_timeout_s * 10, 1800.0)
        status, cl_or_mat, dt = solve_leaf_cegis(m, mode, cur_path, tout, seed_clauses=seed_cl)
        if status == "counterexample":
            raise RuntimeError(f"COUNTEREXAMPLE FOUND at {cur_path}: {cl_or_mat}")
        if status == "unsat":
            core = shrink_leaf_core(m, mode, cur_path, cl_or_mat)
            print(f"    -> leaf {cur_path} UNSAT: {len(cl_or_mat)}->{len(core)} core in {dt:.1f}s", flush=True)
            return [(cur_path, [list(a) for a in core], round(dt, 2), len(cl_or_mat))]

        print(f"    .. splitting {cur_path} after {dt:.1f}s ({len(cl_or_mat)} clauses carried forward)", flush=True)
        # Timeout -> split on next live predicate!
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
        assert chosen is not None, f"No predicate left to split at {cur_path}"
        res = []
        res.extend(rec(cur_path + [(chosen, 0)], cl_or_mat))
        res.extend(rec(cur_path + [(chosen, 1)], cl_or_mat))
        return res

    return rec(path, None)


def worker_verify_leaf(job):
    m, mode, path, core_list, run_cvc5, check_proofs = job
    core = [tuple(a) for a in core_list]
    info = cross_verify_leaf(m, mode, path, core, run_cvc5, check_proofs)
    return path, len(core), info


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--m", type=int, default=9)
    p.add_argument("--mode", default="full")
    p.add_argument("--init-depth", type=int, default=4)
    p.add_argument("--max-depth", type=int, default=8)
    p.add_argument("--cegis-timeout", type=float, default=60.0)
    p.add_argument("--cvc5", action="store_true")
    p.add_argument("--no-check-proofs", action="store_true")
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--save", required=True)
    p.add_argument("--verify-existing", default=None, help="Skip Phase 1 and verify leaves in existing JSON")
    args = p.parse_args()

    t0 = time.perf_counter()
    if args.verify_existing:
        with open(args.verify_existing) as f:
            data = json.load(f)
        leaves = [(lf["path"], lf["core"]) for lf in data["leaves"]]
        m = data["m"]
        mode = data["mode"]
        print(f"Loaded {len(leaves)} leaves from {args.verify_existing}", flush=True)
    else:
        preds = build_split_predicates(args.m)
        live_paths = [[]]
        for _ in range(args.init_depth):
            next_paths = []
            for path in live_paths:
                C_a, cons_a = build_base_formula(args.m, args.mode, "alt")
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

        print(f"Phase 1: Tree-CEGIS on {len(live_paths)} initial branches (m={args.m}, mode={args.mode}, timeout={args.cegis_timeout}s)...", flush=True)
        jobs = [(args.m, args.mode, path, args.cegis_timeout, args.max_depth) for path in live_paths]
        leaves_full = []
        with mp.Pool(args.workers) as pool:
            for res_list in pool.imap_unordered(worker_solve_only, jobs):
                for lpath, lcore, dt, ncl in res_list:
                    print(f"  SOLVED leaf {lpath}: cegis={ncl}->{len(lcore)} core in {dt}s", flush=True)
                    leaves_full.append({"path": lpath, "core_size": len(lcore), "cegis_clauses": ncl, "cegis_s": dt, "core": lcore})
        with open(args.save, "w") as f:
            json.dump({"m": args.m, "mode": args.mode, "total_leaves": len(leaves_full), "leaves": leaves_full}, f)
        print(f"Phase 1 COMPLETE: {len(leaves_full)} leaves saved to {args.save} in {time.perf_counter()-t0:.1f}s!", flush=True)
        leaves = [(lf["path"], lf["core"]) for lf in leaves_full]
        m, mode = args.m, args.mode

    print(f"Phase 2: Cross-verifying {len(leaves)} leaves (Z3 Zhang + Z3 Alt{' + cvc5' if args.cvc5 else ''})...", flush=True)
    vjobs = [(m, mode, path, core, args.cvc5, not args.no_check_proofs) for path, core in leaves]
    verified = []
    with mp.Pool(args.workers) as pool:
        for path, k_len, info in pool.imap_unordered(worker_verify_leaf, vjobs):
            print(f"  VERIFIED leaf {path} (core={k_len}): {info}", flush=True)
            verified.append({"path": path, "core_size": k_len, "info": info})

    out_v = args.save.replace(".json", "_verified.json")
    with open(out_v, "w") as f:
        json.dump({"m": m, "mode": mode, "total_leaves": len(verified), "leaves": verified}, f, indent=2)
    print(f"ALL {len(verified)} LEAVES VERIFIED in {time.perf_counter()-t0:.1f}s -> {out_v}!", flush=True)
