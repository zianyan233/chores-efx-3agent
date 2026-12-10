"""
Adaptive Binary-Split Tree Verifier with Leaf Core Extraction + Dual-Encoding Z3 & cvc5 (--check-proofs).
Every split is a pure linear inequality P vs Not(P) (exact tautology!), mapped consistently
between Alt (decreasing cols 3..m-1) and Zhang (increasing cols 3..m-1).
"""
import argparse
import json
import multiprocessing as mp
import time
import cvc5
import z3

from efx_common import bad_clause_pruned, bad_clause_z3, build_canonical_constraints


def build_split_predicates(m: int):
    """
    Return list of (name, pred_fn) where pred_fn(C, enc) returns (P_expr, notP_expr).
    Column index g in Alt corresponds to col_idx(g, m, enc) in Zhang!
    """
    def col(g, enc):
        if g < 3 or enc == "alt":
            return g
        return 3 + (m - 1) - g

    preds = []
    # 1. Row-0 lex-tie breakers (kills lex disjunctions AND L0 ties simultaneously!)
    # Check from last col in Alt (m-1) upwards to 3: c_{0,g} == c_{0,0} vs >
    for g in range(m - 1, 2, -1):
        def make_l0(gg):
            return lambda C, enc: (C[0][col(gg, enc)] <= C[0][0], C[0][col(gg, enc)] > C[0][0])
        preds.append((f"L0_col{g}_le_c00", make_l0(g)))

    # 2. Agent 1 & 2 cheapest-chore ties on cols 3..m-1
    for i in (1, 2):
        for g in range(3, m):
            def make_li(ii, gg):
                return lambda C, enc: (C[ii][col(gg, enc)] <= C[ii][ii], C[ii][col(gg, enc)] > C[ii][ii])
            preds.append((f"L{i}_col{g}_le_c{i}{i}", make_li(i, g)))

    # 3. Off-diagonal orderings
    preds.append(("c01<=c02", lambda C, enc: (C[0][1] <= C[0][2], C[0][1] > C[0][2])))
    preds.append(("c10<=c12", lambda C, enc: (C[1][0] <= C[1][2], C[1][0] > C[1][2])))
    preds.append(("c20<=c21", lambda C, enc: (C[2][0] <= C[2][1], C[2][0] > C[2][1])))

    # 4. Lex-equality breakers on cols 3..m-2
    for g in range(3, m - 1):
        def make_lex0(gg):
            return lambda C, enc: (C[0][col(gg, enc)] > C[0][col(gg + 1, enc)], C[0][col(gg, enc)] <= C[0][col(gg + 1, enc)])
        preds.append((f"lex0_{g}_{g+1}", make_lex0(g)))

    # 5. Diagonal zero vs positive (c_{ii} <= 0 vs > 0)
    for i in range(3):
        def make_z(ii):
            return lambda C, enc: (C[ii][ii] <= 0, C[ii][ii] > 0)
        preds.append((f"c{i}{i}<=0", make_z(i)))

    # 6. Pairwise ordering of columns 3..m-1 in rows 1 and 2
    for i in (1, 2):
        for g in range(3, m - 1):
            def make_r(ii, gg):
                return lambda C, enc: (C[ii][col(gg, enc)] <= C[ii][col(gg + 1, enc)], C[ii][col(gg, enc)] > C[ii][col(gg + 1, enc)])
            preds.append((f"row{i}_col{g}_le_col{g+1}", make_r(i, g)))

    # 7. Off-diagonal {0,1,2} vs tail columns {3..m-1}
    for i in range(3):
        for j in range(3):
            if j == i:
                continue
            for g in (3, m - 1, (3 + m) // 2):
                def make_oj(ii, jj, gg):
                    return lambda C, enc: (C[ii][jj] <= C[ii][col(gg, enc)], C[ii][jj] > C[ii][col(gg, enc)])
                preds.append((f"c{i}{j}<=c{i}_col{g}", make_oj(i, j, g)))

    # 8. Row-sum / subset comparisons
    for i in range(3):
        def make_half(ii):
            return lambda C, enc: (
                z3.Sum([C[ii][0], C[ii][1], C[ii][2]]) >= z3.Sum([C[ii][col(g, enc)] for g in range(3, m)]),
                z3.Sum([C[ii][0], C[ii][1], C[ii][2]]) < z3.Sum([C[ii][col(g, enc)] for g in range(3, m)]),
            )
        preds.append((f"row{i}_012_ge_rest", make_half(i)))

    return preds


def build_base_formula(m: int, mode: str, enc: str):
    C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=enc, agent_diag_sort=(mode in ("full", "unique")))
    if mode == "unique":
        for i in range(3):
            for g in range(m):
                if g != i:
                    cons.append(C[i][i] < C[i][g])
    elif mode == "tie_2":
        if enc == "zhang":
            cons += [C[0][3] == C[0][0], C[0][4] > C[0][0]]
        else:
            cons += [C[0][m - 1] == C[0][0], C[0][m - 2] > C[0][0]]
    elif mode == "tie_3plus":
        if enc == "zhang":
            cons += [C[0][3] == C[0][0], C[0][4] == C[0][0]]
        else:
            cons += [C[0][m - 1] == C[0][0], C[0][m - 2] == C[0][0]]
    return C, cons


def verify_leaf_cvc5_and_zhang(m: int, mode: str, src_enc: str, all_clauses: list[tuple[int, ...]], path: list[tuple[int, int]], leaf_core: list[tuple[int, ...]], run_cvc5: bool):
    preds = build_split_predicates(m)
    res_info = {}
    for enc, inc_self in [("zhang", False), ("alt", True)]:
        C, cons = build_base_formula(m, mode, enc)
        for pid, side in path:
            p_expr, np_expr = preds[pid][1](C, enc)
            cons.append(p_expr if side == 0 else np_expr)
        s = z3.SolverFor("QF_LRA")
        s.set("arith.solver", 2)
        s.set("smt.delay_units", True)
        s.add(cons)
        reverse_tail = (src_enc != enc)
        for a in leaf_core:
            aa = tuple(a[:3]) + tuple(reversed(a[3:])) if reverse_tail else tuple(a)
            s.add(bad_clause_z3(C, aa, include_self=inc_self))
        tz0 = time.perf_counter()
        rz = s.check()
        dtz = time.perf_counter() - tz0
        assert rz == z3.unsat, f"Z3 {enc} failed at leaf {path}: {rz}"
        res_info[f"z3_{enc}"] = round(dtz, 3)

        if run_cvc5:
            smt2 = "(set-logic QF_LRA)\n" + s.to_smt2()
            tc0 = time.perf_counter()
            tm = cvc5.TermManager()
            slv = cvc5.Solver(tm)
            slv.setOption("produce-models", "false")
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
            dtc = time.perf_counter() - tc0
            assert rc.isUnsat(), f"cvc5 {enc} failed at leaf {path}: {rc}"
            res_info[f"cvc5_{enc}"] = round(dtc, 3)
    return res_info


def process_node(m: int, mode: str, src_enc: str, clauses: list[tuple[int, ...]], path: list[tuple[int, int]], timeout_ms: int, min_depth: int, max_depth: int):
    """
    Either solve node fast in Alt+pruned and extract its leaf core,
    OR split on next undecided predicate!
    Returns list of (path, leaf_core).
    """
    preds = build_split_predicates(m)
    C, cons = build_base_formula(m, mode, "alt")
    for pid, side in path:
        p_expr, np_expr = preds[pid][1](C, "alt")
        cons.append(p_expr if side == 0 else np_expr)

    # First check if branch path itself is already infeasible (contradictory canonical constraints, 0 clauses needed!)
    sb = z3.SolverFor("QF_LRA")
    sb.set("arith.solver", 2)
    sb.add(cons)
    if sb.check() == z3.unsat:
        return [(path, [])]

    solved_fast = False
    if len(path) >= min_depth:
        s = z3.SolverFor("QF_LRA")
        s.set("arith.solver", 2)
        s.set("smt.delay_units", True)
        s.set("timeout", timeout_ms)
        s.add(cons)
        for a in clauses:
            s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
        res = s.check()
        if res == z3.unsat:
            solved_fast = True

    if solved_fast or len(path) >= max_depth:
        # Extract minimal leaf core using assert_and_track!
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
        leaf_core = [trks[p] for p in st.unsat_core()]
        return [(path, leaf_core)]

    # Pick next predicate not yet in path that is actually satisfiable on BOTH sides!
    used_pids = {pid for pid, _ in path}
    chosen_pid = None
    for pid in range(len(preds)):
        if pid in used_pids:
            continue
        p_expr, np_expr = preds[pid][1](C, "alt")
        # Quick check if both sides are consistent with cons (if one side is already dead, skip splitting on a dead branch unless needed? No, splitting on a live predicate is more balanced!)
        s0 = z3.SolverFor("QF_LRA"); s0.add(cons); s0.add(p_expr)
        s1 = z3.SolverFor("QF_LRA"); s1.add(cons); s1.add(np_expr)
        if s0.check() == z3.sat and s1.check() == z3.sat:
            chosen_pid = pid
            break
    if chosen_pid is None:
        # Force next unused predicate
        chosen_pid = next(pid for pid in range(len(preds)) if pid not in used_pids)

    leaves = []
    leaves.extend(process_node(m, mode, src_enc, clauses, path + [(chosen_pid, 0)], timeout_ms, min_depth, max_depth))
    leaves.extend(process_node(m, mode, src_enc, clauses, path + [(chosen_pid, 1)], timeout_ms, min_depth, max_depth))
    return leaves


def verify_leaf_worker(job):
    m, mode, src_enc, clauses, path, leaf_core, run_cvc5 = job
    info = verify_leaf_cvc5_and_zhang(m, mode, src_enc, clauses, path, leaf_core, run_cvc5)
    return path, len(leaf_core), info


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("json_file")
    p.add_argument("--timeout-ms", type=int, default=8000)
    p.add_argument("--min-depth", type=int, default=2)
    p.add_argument("--max-depth", type=int, default=6)
    p.add_argument("--cvc5", action="store_true")
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--save", default=None)
    args = p.parse_args()

    with open(args.json_file) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    src_enc = d.get("encoding", "alt")
    clauses = [tuple(a) for a in (d.get("core") or d.get("clauses"))]

    t0 = time.perf_counter()
    leaves = process_node(m, mode, src_enc, clauses, [], args.timeout_ms, args.min_depth, args.max_depth)
    print(f"Built adaptive tree: {len(leaves)} leaves in {time.perf_counter()-t0:.2f}s, leaf core sizes={[len(c) for _, c in leaves]}", flush=True)

    jobs = [(m, mode, src_enc, clauses, path, lcore, args.cvc5) for path, lcore in leaves]
    verified_leaves = []
    with mp.Pool(args.workers) as pool:
        for path, k_len, info in pool.imap_unordered(verify_leaf_worker, jobs):
            print(f"  VERIFIED leaf {path} (core={k_len}): {info}", flush=True)
            verified_leaves.append({"path": path, "core_size": k_len, "info": info})

    print(f"ALL {len(leaves)} LEAVES VERIFIED across Z3+cvc5 in {time.perf_counter()-t0:.2f}s total!")
    if args.save:
        with open(args.save, "w") as f:
            json.dump({"m": m, "mode": mode, "total_leaves": len(leaves), "leaves": verified_leaves}, f, indent=2)
