"""
Distributed Balanced-Split Verifier for 3-Agent, m-Chore EFX.
Supports:
  - Balanced 50/50 within-row linear tautology splits mapped identically between Alt and Zhang encodings.
  - Mode 'ckpt': core extraction directly from global UNSAT clauses (m9_full_ckpt.json).
  - Mode 'cegis': fresh adaptive CEGIS inside the leaf + core extraction.
  - Full dual-encoding + dual-solver verification:
      * Z3 Zhang (unit row sums, unpruned Bad_a j != i)
      * Z3 Alt   (pos row sums,  unpruned Bad_a include_self=True)
      * cvc5 Zhang (--produce-proofs --check-proofs)
      * cvc5 Alt   (--produce-proofs --check-proofs)
  - Adaptive splitting whenever Z3 or cvc5 exceeds timeout, plus sharded JSONL checkpointing.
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
    lex_le_col_clean,
    model_to_fractions_safe,
)
from solve_split import clause_lit_weight
from tree_verify import build_base_formula


def _col(g: int, m: int, enc: str) -> int:
    if g < 3 or enc == "alt":
        return g
    return 3 + (m - 1) - g


def build_balanced_predicates(m: int):
    """
    Balanced 50/50 split predicates FIRST, tie-breakers LAST.
    Every predicate returns (P_expr, notP_expr) where notP_expr is exact negation of P_expr,
    mapped identically between Alt (cols 3..m-1 descending) and Zhang (cols 3..m-1 ascending).
    """
    preds = []

    def col(g, enc):
        return _col(g, m, enc)

    # 1. Off-diagonal {0,1,2} symmetry-unrelated orderings (balanced ~50/50)
    preds.append(("c01<=c02", lambda C, enc: (C[0][1] <= C[0][2], C[0][1] > C[0][2])))
    preds.append(("c10<=c12", lambda C, enc: (C[1][0] <= C[1][2], C[1][0] > C[1][2])))
    preds.append(("c20<=c21", lambda C, enc: (C[2][0] <= C[2][1], C[2][0] > C[2][1])))

    # 2. Row-sum / half-sum comparisons (balanced linear hyperplanes)
    for i in range(3):
        def make_half(ii):
            return lambda C, enc: (
                z3.Sum([C[ii][0], C[ii][1], C[ii][2]]) >= z3.Sum([C[ii][col(g, enc)] for g in range(3, m)]),
                z3.Sum([C[ii][0], C[ii][1], C[ii][2]]) < z3.Sum([C[ii][col(g, enc)] for g in range(3, m)]),
            )
        preds.append((f"row{i}_012_ge_rest", make_half(i)))

    if m == 9:
        for i in (1, 2):
            def make_mid(ii):
                return lambda C, enc: (
                    z3.Sum([C[ii][col(3, enc)], C[ii][col(4, enc)], C[ii][col(5, enc)]])
                    <= z3.Sum([C[ii][col(6, enc)], C[ii][col(7, enc)], C[ii][col(8, enc)]]),
                    z3.Sum([C[ii][col(3, enc)], C[ii][col(4, enc)], C[ii][col(5, enc)]])
                    > z3.Sum([C[ii][col(6, enc)], C[ii][col(7, enc)], C[ii][col(8, enc)]]),
                )
            preds.append((f"row{i}_345_le_678", make_mid(i)))

    # 3. Pairwise adjacent comparisons on columns 3..m-1 in rows 1 and 2
    for g in range(3, m - 1):
        for i in (1, 2):
            def make_adj(ii, gg):
                return lambda C, enc: (
                    C[ii][col(gg, enc)] <= C[ii][col(gg + 1, enc)],
                    C[ii][col(gg, enc)] > C[ii][col(gg + 1, enc)],
                )
            preds.append((f"row{i}_col{g}_le_col{g+1}", make_adj(i, g)))

    # 4. Non-adjacent comparisons on columns 3..m-1 in rows 1 and 2
    if m >= 9:
        for g1, g2 in ((3, 6), (4, 7), (5, 8)):
            for i in (1, 2):
                def make_nonadj(ii, ga, gb):
                    return lambda C, enc: (
                        C[ii][col(ga, enc)] <= C[ii][col(gb, enc)],
                        C[ii][col(ga, enc)] > C[ii][col(gb, enc)],
                    )
                preds.append((f"row{i}_col{g1}_le_col{g2}", make_nonadj(i, g1, g2)))

    # 5. Off-diagonal {0,1,2} vs tail columns {3..m-1}
    tail_picks = [g for g in (3, 5, 6, m - 1) if 3 <= g < m]
    for g in tail_picks:
        for i in range(3):
            for j in range(3):
                if j == i:
                    continue
                def make_oj(ii, jj, gg):
                    return lambda C, enc: (
                        C[ii][jj] <= C[ii][col(gg, enc)],
                        C[ii][jj] > C[ii][col(gg, enc)],
                    )
                preds.append((f"c{i}{j}<=c{i}_col{g}", make_oj(i, j, g)))

    # 6. Tie-breakers LAST (used only at deep branches if needed)
    for g in range(m - 1, 2, -1):
        def make_l0(gg):
            return lambda C, enc: (C[0][col(gg, enc)] <= C[0][0], C[0][col(gg, enc)] > C[0][0])
        preds.append((f"L0_col{g}_le_c00", make_l0(g)))

    for g in range(3, m - 1):
        def make_lex0(gg):
            return lambda C, enc: (
                C[0][col(gg, enc)] > C[0][col(gg + 1, enc)],
                C[0][col(gg, enc)] <= C[0][col(gg + 1, enc)],
            )
        preds.append((f"lex0_{g}_{g+1}", make_lex0(g)))

    for i in (1, 2):
        for g in range(3, m):
            def make_li(ii, gg):
                return lambda C, enc: (
                    C[ii][col(gg, enc)] <= C[ii][ii],
                    C[ii][col(gg, enc)] > C[ii][ii],
                )
            preds.append((f"L{i}_col{g}_le_c{i}{i}", make_li(i, g)))

    for i in range(3):
        def make_z(ii):
            return lambda C, enc: (C[ii][ii] <= 0, C[ii][ii] > 0)
        preds.append((f"c{i}{i}<=0", make_z(i)))

    return preds


def apply_path(C, cons, preds, path, enc):
    for pid, side in path:
        pe, npe = preds[pid][1](C, enc)
        cons.append(pe if side == 0 else npe)


def is_branch_sat(m: int, mode: str, preds, path, enc: str = "alt") -> bool:
    C, cons = build_base_formula(m, mode, enc)
    apply_path(C, cons, preds, path, enc)
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.add(cons)
    return s.check() == z3.sat


def choose_split_pid(m: int, mode: str, preds, path) -> int | None:
    used = {pid for pid, _ in path}
    C, cons = build_base_formula(m, mode, "alt")
    apply_path(C, cons, preds, path, "alt")
    for pid in range(len(preds)):
        if pid in used:
            continue
        pe, npe = preds[pid][1](C, "alt")
        s0 = z3.SolverFor("QF_LRA"); s0.set("arith.solver", 2); s0.add(cons); s0.add(pe)
        if s0.check() != z3.sat:
            continue
        s1 = z3.SolverFor("QF_LRA"); s1.set("arith.solver", 2); s1.add(cons); s1.add(npe)
        if s1.check() == z3.sat:
            return pid
    return None


def build_initial_manifest(m: int, mode: str, init_depth: int) -> list[list[list[int]]]:
    preds = build_balanced_predicates(m)
    paths = [[]]
    for _ in range(init_depth):
        nxt = []
        for p in paths:
            pid = choose_split_pid(m, mode, preds, p)
            if pid is None:
                nxt.append(p)
            else:
                nxt.append(p + [[pid, 0]])
                nxt.append(p + [[pid, 1]])
        paths = nxt
    return paths


def extract_core_from_clauses(
    m: int,
    mode: str,
    preds,
    path,
    clauses: list[tuple[int, ...]],
    timeout_s: float,
    minimize: bool = False,
):
    t0 = time.perf_counter()
    C, cons = build_base_formula(m, mode, "alt")
    apply_path(C, cons, preds, path, "alt")
    st = z3.SolverFor("QF_LRA")
    st.set("arith.solver", 2)
    st.set("smt.delay_units", True)
    if minimize:
        st.set("core.minimize", True)
    st.set("timeout", max(500, int(timeout_s * 1000)))
    st.add(cons)
    trks = {}
    for idx, a in enumerate(clauses):
        p = z3.Bool(f"t_{idx}")
        trks[p] = tuple(a)
        st.assert_and_track(bad_clause_pruned(C, tuple(a), disjoint_argmins=True, encoding="alt"), p)
    rz = st.check()
    dt = time.perf_counter() - t0
    if rz == z3.unsat:
        core = [trks[p] for p in st.unsat_core()]
        return "unsat", core, dt
    if rz == z3.unknown:
        return "timeout", [], dt
    return "sat", [], dt


def solve_leaf_cegis_and_core(m: int, mode: str, preds, path, timeout_s: float, seed_clauses=None):
    t0 = time.perf_counter()
    C, cons = build_base_formula(m, mode, "alt")
    apply_path(C, cons, preds, path, "alt")
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.set("smt.delay_units", True)
    s.add(cons)

    added_set = set()
    added_list = []
    if seed_clauses:
        for a in seed_clauses:
            ta = tuple(a)
            if ta not in added_set:
                added_set.add(ta)
                added_list.append(ta)
                s.add(bad_clause_pruned(C, ta, disjoint_argmins=True, encoding="alt"))

    while True:
        rem = timeout_s - (time.perf_counter() - t0)
        if rem <= 0.2:
            return "timeout", added_list, time.perf_counter() - t0
        s.set("timeout", max(200, int(rem * 1000)))
        res = s.check()
        if res == z3.unsat:
            break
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

    rem_core = max(5.0, timeout_s - (time.perf_counter() - t0))
    status, core, _ = extract_core_from_clauses(m, mode, preds, path, added_list, rem_core)
    dt = time.perf_counter() - t0
    if status == "unsat":
        return "unsat", core, dt
    return status, added_list, dt


def _run_cvc5_smt2(smt2_str: str, check_proofs: bool, cvc5_timeout_s: float, tag: str):
    tc0 = time.perf_counter()
    tm = cvc5.TermManager()
    slv = cvc5.Solver(tm)
    slv.setOption("produce-models", "false")
    if check_proofs:
        slv.setOption("produce-proofs", "true")
        slv.setOption("check-proofs", "true")
    if cvc5_timeout_s > 0:
        slv.setOption("tlimit-per", str(int(cvc5_timeout_s * 1000)))
    parser = cvc5.InputParser(slv)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, smt2_str, f"{tag}.smt2")
    sm = parser.getSymbolManager()
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        cmd.invoke(slv, sm)
    rc = slv.checkSat()
    return rc, round(time.perf_counter() - tc0, 2)


def cross_verify_core(
    m: int,
    mode: str,
    preds,
    path,
    leaf_core: list[tuple[int, ...]],
    run_cvc5: bool,
    check_proofs: bool,
    z3_timeout_s: float,
    cvc5_timeout_s: float,
):
    info = {}
    smt2_by_enc = {}

    # 1 & 2: Z3 unpruned checks in fastest-fail order (Alt first, then Zhang)
    for enc, inc_self in [("alt", True), ("zhang", False)]:
        C, cons = build_base_formula(m, mode, enc)
        apply_path(C, cons, preds, path, enc)
        sz = z3.SolverFor("QF_LRA")
        sz.set("arith.solver", 2)
        sz.set("smt.delay_units", True)
        if z3_timeout_s > 0:
            sz.set("timeout", max(500, int(z3_timeout_s * 1000)))
        sz.add(cons)
        rev = (enc != "alt")
        for a in leaf_core:
            aa = tuple(a[:3]) + tuple(reversed(a[3:])) if rev else tuple(a)
            sz.add(bad_clause_z3(C, aa, include_self=inc_self))
        tz0 = time.perf_counter()
        rz = sz.check()
        dt_z = round(time.perf_counter() - tz0, 2)
        if rz == z3.unknown:
            return "timeout", f"z3_{enc}", info
        if rz != z3.unsat:
            return f"sat_z3_{enc}", enc, info
        info[f"z3_{enc}_s"] = dt_z
        if run_cvc5 and enc == "alt":
            smt2_lines = [ln for ln in sz.to_smt2().splitlines() if ln.strip() != "(check-sat)"]
            smt2_by_enc["alt"] = "(set-logic QF_LRA)\n" + "\n".join(smt2_lines)

    if run_cvc5:
        # 3: cvc5 Alt (unpruned Bad_a, include_self=True, --produce-proofs --check-proofs)
        rc_alt, dt_alt = _run_cvc5_smt2(smt2_by_enc["alt"], check_proofs, cvc5_timeout_s, "leaf_alt")
        if rc_alt.isUnknown():
            return "timeout", "cvc5_alt", info
        if not rc_alt.isUnsat():
            return "sat_cvc5_alt", "alt", info
        info["cvc5_alt_s"] = dt_alt

        # 4: cvc5 Zhang (pruned Bad_a, unit row sums, 16-way disjointness, --produce-proofs --check-proofs)
        C_z, cons_z = build_base_formula(m, mode, "zhang")
        apply_path(C_z, cons_z, preds, path, "zhang")
        sz_p = z3.SolverFor("QF_LRA")
        sz_p.add(cons_z)
        for a in leaf_core:
            aa = tuple(a[:3]) + tuple(reversed(a[3:]))
            sz_p.add(bad_clause_pruned(C_z, aa, disjoint_argmins=True, encoding="zhang"))
        smt2_zp_lines = [ln for ln in sz_p.to_smt2().splitlines() if ln.strip() != "(check-sat)"]
        smt2_zp = "(set-logic QF_LRA)\n" + "\n".join(smt2_zp_lines)
        rc_zp, dt_zp = _run_cvc5_smt2(smt2_zp, check_proofs, cvc5_timeout_s, "leaf_zhang_pruned")
        if rc_zp.isUnknown():
            return "timeout", "cvc5_zhang_pruned", info
        if not rc_zp.isUnsat():
            return "sat_cvc5_zhang_pruned", "zhang", info
        info["cvc5_zhang_pruned_s"] = dt_zp

    return "ok", "", info


_G_CLAUSES = None


def _init_worker(clauses):
    global _G_CLAUSES
    _G_CLAUSES = clauses


def verify_z3_pruned_pair(
    m: int,
    mode: str,
    preds,
    path,
    leaf_core: list[tuple[int, ...]],
    z3_timeout_s: float,
):
    info = {}
    for enc in ("alt", "zhang"):
        C, cons = build_base_formula(m, mode, enc)
        apply_path(C, cons, preds, path, enc)
        sz = z3.SolverFor("QF_LRA")
        sz.set("arith.solver", 2)
        sz.set("smt.delay_units", True)
        if z3_timeout_s > 0:
            sz.set("timeout", max(500, int(z3_timeout_s * 1000)))
        sz.add(cons)
        rev = (enc != "alt")
        for a in leaf_core:
            aa = tuple(a[:3]) + tuple(reversed(a[3:])) if rev else tuple(a)
            sz.add(bad_clause_pruned(C, aa, disjoint_argmins=True, encoding=enc))
        tz0 = time.perf_counter()
        rz = sz.check()
        dt_z = round(time.perf_counter() - tz0, 2)
        if rz == z3.unknown:
            return "timeout", f"z3_{enc}_pruned", info
        if rz != z3.unsat:
            return f"sat_z3_{enc}_pruned", enc, info
        info[f"z3_{enc}_pruned_s"] = dt_z
    return "ok", "", info


def verify_branch_worker(job):
    branch_idx, init_path, args_dict = job
    m = args_dict["m"]
    mode = args_dict["mode"]
    strategy = args_dict["strategy"]
    core_timeout = args_dict["core_timeout"]
    cvc5_timeout = args_dict["cvc5_timeout"]
    max_depth = args_dict["max_depth"]
    run_cvc5 = args_dict["cvc5"]
    check_proofs = args_dict["check_proofs"]
    max_core_split = args_dict["max_core_split"]
    pruned_z3 = args_dict.get("pruned_z3", False)

    preds = build_balanced_predicates(m)
    leaves = []

    def rec(path, seed_cl):
        if not is_branch_sat(m, mode, preds, path, "alt"):
            # Double check branch infeasibility in Zhang as well
            assert not is_branch_sat(m, mode, preds, path, "zhang"), f"Alt unsat but Zhang sat at {path}"
            leaves.append({
                "path": path,
                "branch_unsat": True,
                "core_size": 0,
                "core": [],
                "info": {"branch_unsat": True},
            })
            return

        at_max = len(path) >= max_depth
        t_lim = core_timeout * 10.0 if at_max else core_timeout

        if strategy == "ckpt":
            st, data, dt = extract_core_from_clauses(m, mode, preds, path, _G_CLAUSES, t_lim)
        else:
            st, data, dt = solve_leaf_cegis_and_core(m, mode, preds, path, t_lim, seed_clauses=seed_cl)

        if st == "counterexample" or st == "sat":
            raise RuntimeError(f"COUNTEREXAMPLE / SAT at {path}: {data}")

        if st == "timeout":
            pid = choose_split_pid(m, mode, preds, path)
            if pid is not None and not at_max:
                next_seed = data if (strategy == "cegis" and data) else seed_cl
                rec(path + [[pid, 0]], next_seed)
                rec(path + [[pid, 1]], next_seed)
                return
            # Last resort at max_depth: give long timeout
            if strategy == "ckpt":
                st, data, dt = extract_core_from_clauses(m, mode, preds, path, _G_CLAUSES, 1800.0)
            else:
                st, data, dt = solve_leaf_cegis_and_core(m, mode, preds, path, 1800.0, seed_clauses=seed_cl)
            assert st == "unsat", f"Failed at max_depth {path}: {st}"

        leaf_core = data
        if max_core_split > 0 and len(leaf_core) > max_core_split and not at_max:
            pid = choose_split_pid(m, mode, preds, path)
            if pid is not None:
                rec(path + [[pid, 0]], leaf_core)
                rec(path + [[pid, 1]], leaf_core)
                return

        c_lim = 1800.0 if at_max else cvc5_timeout
        z_lim = 1800.0 if at_max else max(20.0, core_timeout)
        if pruned_z3 and not run_cvc5:
            cv_st, who, info = verify_z3_pruned_pair(m, mode, preds, path, leaf_core, z_lim)
        else:
            cv_st, who, info = cross_verify_core(
                m, mode, preds, path, leaf_core, run_cvc5, check_proofs, z_lim, c_lim
            )
        if cv_st == "timeout" and not at_max:
            pid = choose_split_pid(m, mode, preds, path)
            if pid is not None:
                rec(path + [[pid, 0]], leaf_core)
                rec(path + [[pid, 1]], leaf_core)
                return
            # Retry once with 1800s if no split left
            if pruned_z3 and not run_cvc5:
                cv_st, who, info = verify_z3_pruned_pair(m, mode, preds, path, leaf_core, 1800.0)
            else:
                cv_st, who, info = cross_verify_core(
                    m, mode, preds, path, leaf_core, run_cvc5, check_proofs, 1800.0, 1800.0
                )
        assert cv_st == "ok", f"Cross-verify failed at {path}: {cv_st} ({who})"
        info["core_s"] = round(dt, 2)
        leaves.append({
            "path": path,
            "branch_unsat": False,
            "core_size": len(leaf_core),
            "core": [list(a) for a in leaf_core],
            "info": info,
        })

    t0 = time.perf_counter()
    rec(init_path, None)
    return branch_idx, leaves, round(time.perf_counter() - t0, 2)


def build_zhang_2way_formula(m: int, mode: str):
    """Equivalent Zhang formulation replacing 16-way disjointness with 2-way disjointness."""
    C = [[z3.Real(f"c_{i}_{g}") for g in range(m)] for i in range(3)]
    cons = []
    for i in range(3):
        for g in range(m):
            cons.append(C[i][g] >= 0)
    for i in range(3):
        cons.append(z3.Sum(C[i]) == 1)
    for i in range(3):
        for g in range(m):
            if g != i:
                cons.append(C[i][i] <= C[i][g])
    for p in range(3):
        for q in range(p + 1, 3):
            for g in range(m):
                if g == p:
                    cons.append(C[q][q] < C[q][p])
                elif g == q:
                    cons.append(C[p][p] < C[p][q])
                else:
                    cons.append(z3.Or(C[p][p] < C[p][g], C[q][q] < C[q][g]))
    if mode in ("full", "unique"):
        cons.append(C[0][0] <= C[1][1])
        cons.append(C[1][1] <= C[2][2])
    for g in range(3, m - 1):
        cons.append(
            lex_le_col_clean(
                [C[0][g], C[1][g], C[2][g]],
                [C[0][g + 1], C[1][g + 1], C[2][g + 1]],
            )
        )
    if mode == "unique":
        for i in range(3):
            for g in range(m):
                if g != i:
                    cons.append(C[i][i] < C[i][g])
    elif mode == "tie_2":
        cons += [C[0][3] == C[0][0], C[0][4] > C[0][0]]
    elif mode == "tie_3plus":
        cons += [C[0][3] == C[0][0], C[0][4] == C[0][0]]
    return C, cons


def verify_cvc5_alt_pruned(
    m: int,
    mode: str,
    preds,
    path,
    leaf_core: list[tuple[int, ...]],
    check_proofs: bool,
    cvc5_timeout_s: float,
):
    C, cons = build_base_formula(m, mode, "alt")
    apply_path(C, cons, preds, path, "alt")
    sz_p = z3.SolverFor("QF_LRA")
    sz_p.add(cons)
    for a in leaf_core:
        sz_p.add(bad_clause_pruned(C, tuple(a), disjoint_argmins=True, encoding="alt"))
    smt2_lines = [ln for ln in sz_p.to_smt2().splitlines() if ln.strip() != "(check-sat)"]
    smt2 = "(set-logic QF_LRA)\n" + "\n".join(smt2_lines)
    rc, dt_c = _run_cvc5_smt2(smt2, check_proofs, cvc5_timeout_s, "leaf_alt_pruned")
    if rc.isUnknown():
        return "timeout", "cvc5_alt_pruned", {}
    if not rc.isUnsat():
        return "sat_cvc5_alt_pruned", "alt", {}
    return "ok", "", {"cvc5_alt_pruned_s": dt_c}


def verify_cvc5_pruned_pair(
    m: int,
    mode: str,
    preds,
    path,
    leaf_core: list[tuple[int, ...]],
    check_proofs: bool,
    cvc5_timeout_s: float,
):
    info = {}
    for enc in ("alt", "zhang"):
        if enc == "alt":
            C, cons = build_base_formula(m, mode, "alt")
        else:
            C, cons = build_zhang_2way_formula(m, mode)
        apply_path(C, cons, preds, path, enc)
        sz_p = z3.SolverFor("QF_LRA")
        sz_p.add(cons)
        rev = (enc != "alt")
        for a in leaf_core:
            aa = tuple(a[:3]) + tuple(reversed(a[3:])) if rev else tuple(a)
            sz_p.add(bad_clause_pruned(C, aa, disjoint_argmins=True, encoding=enc))
        smt2_lines = [ln for ln in sz_p.to_smt2().splitlines() if ln.strip() != "(check-sat)"]
        smt2 = "(set-logic QF_LRA)\n" + "\n".join(smt2_lines)
        rc, dt_c = _run_cvc5_smt2(smt2, check_proofs, cvc5_timeout_s, f"leaf_{enc}_pruned")
        if rc.isUnknown():
            return "timeout", f"cvc5_{enc}_pruned", info
        if not rc.isUnsat():
            return f"sat_cvc5_{enc}_pruned", enc, info
        key = "cvc5_alt_pruned_s" if enc == "alt" else "cvc5_zhang_2way_pruned_s"
        info[key] = dt_c
    return "ok", "", info


def verify_leaf_stage2_worker(job):
    leaf_idx, leaf, args_dict = job
    m = args_dict["m"]
    mode = args_dict["mode"]
    cvc5_timeout = args_dict["cvc5_timeout"]
    max_depth = args_dict["max_depth"]
    check_proofs = args_dict["check_proofs"]
    core_timeout = args_dict["core_timeout"]
    pruned_z3 = args_dict.get("pruned_z3", False)

    preds = build_balanced_predicates(m)
    out_leaves = []

    def rec_s2(path, seed_core, existing_info):
        if seed_core is None and not is_branch_sat(m, mode, preds, path, "alt"):
            # Verify branch infeasibility in cvc5 for BOTH alt and zhang
            for enc in ("alt", "zhang"):
                C_b, cons_b = build_base_formula(m, mode, enc)
                apply_path(C_b, cons_b, preds, path, enc)
                sz_b = z3.SolverFor("QF_LRA")
                sz_b.add(cons_b)
                smt2 = "(set-logic QF_LRA)\n" + "\n".join(
                    ln for ln in sz_b.to_smt2().splitlines() if ln.strip() != "(check-sat)"
                )
                rc_b, _ = _run_cvc5_smt2(smt2, check_proofs, 60.0, f"branch_unsat_{enc}")
                assert rc_b.isUnsat(), f"cvc5 branch_unsat failed ({enc}) at {path}: {rc_b}"
            out_leaves.append({
                "path": path,
                "branch_unsat": True,
                "core_size": 0,
                "core": [],
                "info": {"branch_unsat": True, "cvc5_branch_unsat_verified": True},
            })
            return

        at_max = len(path) >= max_depth
        c_lim = 1800.0 if at_max else cvc5_timeout

        def _verify_z3_and_maybe_split(cur_core):
            if pruned_z3:
                cv_z3_st, who_z3, inf = verify_z3_pruned_pair(
                    m, mode, preds, path, cur_core, 1800.0 if at_max else 25.0
                )
            else:
                cv_z3_st, who_z3, inf = cross_verify_core(
                    m, mode, preds, path, cur_core, False, check_proofs, 1800.0 if at_max else 25.0, c_lim
                )
            if cv_z3_st == "timeout" and not at_max:
                pid = choose_split_pid(m, mode, preds, path)
                if pid is not None:
                    rec_s2(path + [[pid, 0]], cur_core, None)
                    rec_s2(path + [[pid, 1]], cur_core, None)
                    return None
                if pruned_z3:
                    cv_z3_st, who_z3, inf = verify_z3_pruned_pair(m, mode, preds, path, cur_core, 1800.0)
                else:
                    cv_z3_st, who_z3, inf = cross_verify_core(
                        m, mode, preds, path, cur_core, False, check_proofs, 1800.0, c_lim
                    )
            assert cv_z3_st == "ok", f"Z3 verify failed at {path}: {cv_z3_st} ({who_z3})"
            return inf

        if seed_core is not None and existing_info is not None:
            if len(seed_core) > 220 and not at_max:
                pid = choose_split_pid(m, mode, preds, path)
                if pid is not None:
                    rec_s2(path + [[pid, 0]], seed_core, None)
                    rec_s2(path + [[pid, 1]], seed_core, None)
                    return
            if len(seed_core) > 60:
                st_m, data_m, dt_m = extract_core_from_clauses(m, mode, preds, path, seed_core, 5.0, minimize=True)
                if st_m == "unsat" and len(data_m) < len(seed_core):
                    leaf_core = [tuple(a) for a in data_m]
                    if len(leaf_core) > 120 and not at_max:
                        pid = choose_split_pid(m, mode, preds, path)
                        if pid is not None:
                            rec_s2(path + [[pid, 0]], leaf_core, None)
                            rec_s2(path + [[pid, 1]], leaf_core, None)
                            return
                    info_base = _verify_z3_and_maybe_split(leaf_core)
                    if info_base is None:
                        return
                    info_base["core_s"] = round(dt_m, 2)
                else:
                    leaf_core = [tuple(a) for a in seed_core]
                    info_base = dict(existing_info)
                    if len(leaf_core) > 140 and not at_max:
                        pid = choose_split_pid(m, mode, preds, path)
                        if pid is not None:
                            rec_s2(path + [[pid, 0]], leaf_core, None)
                            rec_s2(path + [[pid, 1]], leaf_core, None)
                            return
            else:
                leaf_core = [tuple(a) for a in seed_core]
                info_base = dict(existing_info)
        else:
            if not is_branch_sat(m, mode, preds, path, "alt"):
                rec_s2(path, None, None)
                return
            t_lim = core_timeout * 10.0 if at_max else core_timeout
            assert seed_core is not None, f"Missing seed_core at {path}"
            st, data, dt = extract_core_from_clauses(
                m, mode, preds, path, seed_core, t_lim, minimize=(len(seed_core) <= 150)
            )
            if st == "timeout":
                pid = choose_split_pid(m, mode, preds, path)
                if pid is not None and not at_max:
                    rec_s2(path + [[pid, 0]], seed_core, None)
                    rec_s2(path + [[pid, 1]], seed_core, None)
                    return
                st, data, dt = extract_core_from_clauses(m, mode, preds, path, seed_core, 1800.0, minimize=False)
            assert st == "unsat", f"Failed core extraction at {path}: {st}"
            leaf_core = [tuple(a) for a in data]
            if len(seed_core) > 150 and 60 < len(leaf_core) <= 150:
                st_m, data_m, dt_m = extract_core_from_clauses(m, mode, preds, path, leaf_core, 5.0, minimize=True)
                if st_m == "unsat" and len(data_m) < len(leaf_core):
                    leaf_core = [tuple(a) for a in data_m]
                    dt += dt_m
            if len(leaf_core) > 120 and not at_max:
                pid = choose_split_pid(m, mode, preds, path)
                if pid is not None:
                    rec_s2(path + [[pid, 0]], leaf_core, None)
                    rec_s2(path + [[pid, 1]], leaf_core, None)
                    return
            info_base = _verify_z3_and_maybe_split(leaf_core)
            if info_base is None:
                return
            info_base["core_s"] = round(dt, 2)

        cv_st, who, info_c = verify_cvc5_alt_pruned(
            m, mode, preds, path, leaf_core, check_proofs, c_lim
        )
        if cv_st == "timeout" and not at_max:
            pid = choose_split_pid(m, mode, preds, path)
            if pid is not None:
                rec_s2(path + [[pid, 0]], leaf_core, None)
                rec_s2(path + [[pid, 1]], leaf_core, None)
                return
            cv_st, who, info_c = verify_cvc5_alt_pruned(
                m, mode, preds, path, leaf_core, check_proofs, 1800.0
            )
        assert cv_st == "ok", f"cvc5 pruned failed at {path}: {cv_st} ({who})"
        info_base.update(info_c)
        out_leaves.append({
            "path": path,
            "branch_unsat": False,
            "core_size": len(leaf_core),
            "core": [list(a) for a in leaf_core],
            "info": info_base,
        })

    t0 = time.perf_counter()
    if leaf["branch_unsat"]:
        rec_s2(leaf["path"], None, None)
    else:
        rec_s2(leaf["path"], leaf["core"], leaf["info"])
    return leaf_idx, out_leaves, round(time.perf_counter() - t0, 2)


def run_benchmark(args):
    with open(args.ckpt) as f:
        clauses = [tuple(a) for a in json.load(f)["clauses"]]
    preds = build_balanced_predicates(args.m)
    paths = build_initial_manifest(args.m, args.mode, args.init_depth)
    # Pick 4 evenly spaced paths from the balanced depth-5 tree
    picks = [paths[i] for i in [0, len(paths) // 3, (2 * len(paths)) // 3, len(paths) - 1]]
    print(f"Benchmarking {len(picks)} balanced depth-{args.init_depth} leaves (of {len(paths)})...", flush=True)
    for idx, path in enumerate(picks):
        p_names = [(preds[pid][0], side) for pid, side in path]
        sat = is_branch_sat(args.m, args.mode, preds, path, "alt")
        if not sat:
            print(f"[{idx}] branch unsat: {p_names}", flush=True)
            continue
        st_a, core_a, dt_a = extract_core_from_clauses(args.m, args.mode, preds, path, clauses, 25.0)
        st_b, core_b, dt_b = solve_leaf_cegis_and_core(args.m, args.mode, preds, path, 25.0)
        print(
            f"[{idx}] {p_names}\n"
            f"   Mode A (ckpt 3088->core): {st_a} len={len(core_a)} in {dt_a:.2f}s\n"
            f"   Mode B (fresh cegis->core): {st_b} len={len(core_b)} in {dt_b:.2f}s",
            flush=True,
        )
        chosen_core = core_a if (st_a == "unsat" and (st_b != "unsat" or len(core_a) <= len(core_b))) else (core_b if st_b == "unsat" else None)
        if chosen_core is not None:
            cv_st, who, info = cross_verify_core(
                args.m, args.mode, preds, path, chosen_core, True, True, 30.0, 30.0
            )
            print(f"   Cross-verify (core={len(chosen_core)}): {cv_st} {who} {info}", flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--m", type=int, default=9)
    p.add_argument("--mode", default="full")
    p.add_argument("--ckpt", default="m9_full_ckpt.json")
    p.add_argument("--init-depth", type=int, default=5)
    p.add_argument("--max-depth", type=int, default=14)
    p.add_argument("--strategy", choices=["ckpt", "cegis"], default="ckpt")
    p.add_argument("--core-timeout", type=float, default=15.0)
    p.add_argument("--cvc5-timeout", type=float, default=20.0)
    p.add_argument("--max-core-split", type=int, default=90)
    p.add_argument("--cvc5", action="store_true")
    p.add_argument("--pruned-z3", action="store_true")
    p.add_argument("--no-check-proofs", action="store_true")
    p.add_argument("--workers", type=int, default=7)
    p.add_argument("--bench", action="store_true")
    p.add_argument("--make-manifest", default=None)
    p.add_argument("--manifest", default=None)
    p.add_argument("--shard", default="0/1", help="k/N shard selector or 'all'")
    p.add_argument("--mod-filter", default=None, help="Comma-separated remainders mod N, e.g. '0,1,2,3/10'")
    p.add_argument("--branch-ids", default=None, help="Comma-separated explicit branch indices to run")
    p.add_argument("--stage2-cvc5", action="store_true")
    p.add_argument("--stage1-merged", default=None)
    p.add_argument("--leaf-ids", default=None)
    p.add_argument("--out", default=None)
    args = p.parse_args()

    if args.bench:
        run_benchmark(args)
        return

    if args.stage2_cvc5:
        assert args.stage1_merged and args.out, "--stage1-merged and --out are required for --stage2-cvc5"
        with open(args.stage1_merged) as f:
            s1 = json.load(f)
        all_leaves = s1["leaves"]
        done_leaf_ids = set()
        if os.path.exists(args.out):
            with open(args.out) as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    done_leaf_ids.add(json.loads(line)["leaf_idx"])
        if args.leaf_ids is not None:
            wanted = {int(x) for x in args.leaf_ids.split(",") if x.strip()}
            selected_idx = [i for i in range(len(all_leaves)) if i in wanted and i not in done_leaf_ids]
        elif args.mod_filter is not None:
            rems_s, n_s = args.mod_filter.split("/")
            rems = {int(x) for x in rems_s.split(",") if x.strip()}
            n_mod = int(n_s)
            selected_idx = [i for i in range(len(all_leaves)) if (i % n_mod in rems) and (i not in done_leaf_ids)]
        elif args.shard == "all":
            selected_idx = [i for i in range(len(all_leaves)) if i not in done_leaf_ids]
        else:
            k_str, n_str = args.shard.split("/")
            k_idx, n_shards = int(k_str), int(n_str)
            selected_idx = [i for i in range(len(all_leaves)) if (i % n_shards == k_idx) and (i not in done_leaf_ids)]

        print(
            f"Stage 2 cvc5: {len(selected_idx)} leaves (skipped {len(done_leaf_ids)}) "
            f"| workers={args.workers} cvc5_to={args.cvc5_timeout}s max_depth={args.max_depth}",
            flush=True,
        )
        if not selected_idx:
            return
        args_dict = {
            "m": s1.get("m", args.m),
            "mode": s1.get("mode", args.mode),
            "core_timeout": args.core_timeout,
            "cvc5_timeout": args.cvc5_timeout,
            "max_depth": args.max_depth,
            "check_proofs": not args.no_check_proofs,
            "pruned_z3": args.pruned_z3,
        }
        jobs = [(i, all_leaves[i], args_dict) for i in selected_idx]
        t0 = time.perf_counter()
        completed = 0
        total_out = 0
        with open(args.out, "a") as out_f:
            with mp.Pool(args.workers) as pool:
                for lidx, res_leaves, ldt in pool.imap_unordered(verify_leaf_stage2_worker, jobs):
                    rec = {"leaf_idx": lidx, "elapsed_s": ldt, "leaves": res_leaves}
                    out_f.write(json.dumps(rec) + "\n")
                    out_f.flush()
                    os.fsync(out_f.fileno())
                    completed += 1
                    total_out += len(res_leaves)
                    if completed % 10 == 0 or len(res_leaves) > 1 or completed == len(selected_idx):
                        print(
                            f"  [{completed}/{len(selected_idx)}] leaf {lidx} -> {len(res_leaves)} leaves in {ldt}s",
                            flush=True,
                        )
        print(
            f"STAGE 2 SHARD COMPLETE: {completed} input leaves -> {total_out} output leaves in {time.perf_counter()-t0:.1f}s -> {args.out}",
            flush=True,
        )
        return

    if args.make_manifest:
        t0 = time.perf_counter()
        paths = build_initial_manifest(args.m, args.mode, args.init_depth)
        preds = build_balanced_predicates(args.m)
        manifest = {
            "m": args.m,
            "mode": args.mode,
            "init_depth": args.init_depth,
            "num_branches": len(paths),
            "pred_names": [name for name, _ in preds],
            "branches": [{"branch_idx": i, "path": p} for i, p in enumerate(paths)],
        }
        with open(args.make_manifest, "w") as f:
            json.dump(manifest, f, indent=2)
        print(f"Manifest saved: {len(paths)} branches -> {args.make_manifest} in {time.perf_counter()-t0:.2f}s", flush=True)
        return

    assert args.manifest and args.out, "--manifest and --out are required"
    with open(args.manifest) as f:
        manifest = json.load(f)

    clauses = None
    if args.strategy == "ckpt":
        with open(args.ckpt) as f:
            clauses = [tuple(a) for a in json.load(f)["clauses"]]

    done_ids = set()
    if os.path.exists(args.out):
        with open(args.out) as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                done_ids.add(rec["branch_idx"])

    branches = manifest["branches"]
    if args.branch_ids is not None:
        wanted = {int(x) for x in args.branch_ids.split(",") if x.strip()}
        selected = [b for b in branches if b["branch_idx"] in wanted and b["branch_idx"] not in done_ids]
    elif args.mod_filter is not None:
        rems_s, n_s = args.mod_filter.split("/")
        rems = {int(x) for x in rems_s.split(",") if x.strip()}
        n_mod = int(n_s)
        selected = [
            b for b in branches
            if (b["branch_idx"] % n_mod in rems) and (b["branch_idx"] not in done_ids)
        ]
    elif args.shard == "all":
        selected = [b for b in branches if b["branch_idx"] not in done_ids]
    else:
        k_str, n_str = args.shard.split("/")
        k_idx, n_shards = int(k_str), int(n_str)
        selected = [
            b for b in branches
            if (b["branch_idx"] % n_shards == k_idx) and (b["branch_idx"] not in done_ids)
        ]

    print(
        f"Running {len(selected)} branches (skipped {len(done_ids)} already done) "
        f"| strategy={args.strategy} workers={args.workers} cvc5={args.cvc5} "
        f"| core_to={args.core_timeout}s cvc5_to={args.cvc5_timeout}s",
        flush=True,
    )
    if not selected:
        print("Nothing to do!", flush=True)
        return

    args_dict = {
        "m": args.m,
        "mode": args.mode,
        "strategy": args.strategy,
        "core_timeout": args.core_timeout,
        "cvc5_timeout": args.cvc5_timeout,
        "max_depth": args.max_depth,
        "cvc5": args.cvc5,
        "check_proofs": not args.no_check_proofs,
        "max_core_split": args.max_core_split,
        "pruned_z3": args.pruned_z3,
    }
    jobs = [(b["branch_idx"], b["path"], args_dict) for b in selected]

    t0 = time.perf_counter()
    completed = 0
    total_leaves = 0
    with open(args.out, "a") as out_f:
        with mp.Pool(args.workers, initializer=_init_worker, initargs=(clauses,)) as pool:
            for bidx, leaves, bdt in pool.imap_unordered(verify_branch_worker, jobs):
                rec = {"branch_idx": bidx, "elapsed_s": bdt, "leaves": leaves}
                out_f.write(json.dumps(rec) + "\n")
                out_f.flush()
                os.fsync(out_f.fileno())
                completed += 1
                total_leaves += len(leaves)
                max_c = max((lf["core_size"] for lf in leaves), default=0)
                print(
                    f"  [{completed}/{len(selected)}] branch {bidx} -> {len(leaves)} leaves "
                    f"(max_core={max_c}) in {bdt}s",
                    flush=True,
                )

    print(
        f"SHARD COMPLETE: {completed} branches, {total_leaves} leaves in {time.perf_counter()-t0:.1f}s -> {args.out}",
        flush=True,
    )


if __name__ == "__main__":
    main()
