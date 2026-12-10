"""
Independent Cross-Verification Harness for 3-Agent Chores EFX UNSAT Cores.
Verifies a clause set A* against:
  1) Encoding A (Zhang canonical form: unit row sums, lex-increasing cols, unpruned Bad_a j!=i)
  2) Encoding B (Alt canonical form: positive row sums, lex-decreasing cols, unpruned Bad_a including j==i)
  3) Both Z3 (multiple arith solvers) and cvc5 (with internal proof generation & checking!)
  4) Also verifies split-case cores (unique, tie_2, tie_3plus) under strictly Zhang-canonical equivalents!
"""
import argparse
import json
import time
import cvc5
from cvc5 import Kind
import z3

from efx_common import bad_clause_z3, build_canonical_constraints, lex_le_col_clean, lex_ge_col_clean


def build_split_z3_independent(m: int, mode: str, encoding: str, source_encoding: str, include_self: bool, clauses: list[tuple[int, ...]]):
    """
    Build completely unpruned Z3 constraints in either 'zhang' or 'alt' encoding for any mode:
    'general' (no disjointness), 'full', 'unique', 'tie_2', 'tie_3plus'.
    """
    if mode == "general":
        C, cons = build_canonical_constraints(m, disjoint_argmins=False, encoding=encoding, agent_diag_sort=False)
    elif mode == "full":
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=encoding, agent_diag_sort=True)
    elif mode == "unique":
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=encoding, agent_diag_sort=True)
        for i in range(3):
            for g in range(m):
                if g != i:
                    cons.append(C[i][i] < C[i][g])
    elif mode in ("tie_2", "tie_3plus"):
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding=encoding, agent_diag_sort=False)
        if encoding == "zhang":
            if mode == "tie_2":
                cons.append(C[0][3] == C[0][0])
                cons.append(C[0][4] > C[0][0])
            else:
                cons.append(C[0][3] == C[0][0])
                cons.append(C[0][4] == C[0][0])
        else:
            if mode == "tie_2":
                cons.append(C[0][m - 1] == C[0][0])
                cons.append(C[0][m - 2] > C[0][0])
            else:
                cons.append(C[0][m - 1] == C[0][0])
                cons.append(C[0][m - 2] == C[0][0])
    else:
        raise ValueError(mode)

    mapped_clauses = []
    reverse_tail = (source_encoding != encoding)
    for a in clauses:
        if reverse_tail:
            if mode == "general":
                mapped_clauses.append(tuple(reversed(a)))
            else:
                mapped_clauses.append(tuple(a[:3] + tuple(reversed(a[3:]))))
        else:
            mapped_clauses.append(a)

    for a in mapped_clauses:
        cons.append(bad_clause_z3(C, a, include_self=include_self))
    return C, cons


def verify_with_z3(m: int, mode: str, encoding: str, source_encoding: str, include_self: bool, clauses: list[tuple[int, ...]], arith_solver: int = 2):
    t0 = time.perf_counter()
    C, cons = build_split_z3_independent(m, mode, encoding, source_encoding, include_self, clauses)
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", arith_solver)
    s.add(cons)
    smt2 = "(set-logic QF_LRA)\n" + s.to_smt2()
    res = s.check()
    dt = time.perf_counter() - t0
    return str(res), dt, smt2


def verify_with_cvc5_smt2(smt2_str: str, check_proofs: bool = True):
    """Parse SMT2 string directly using cvc5's parser (zero shared AST code with Z3!)."""
    t0 = time.perf_counter()
    tm = cvc5.TermManager()
    slv = cvc5.Solver(tm)
    slv.setOption("produce-models", "false")
    if check_proofs:
        slv.setOption("produce-proofs", "true")
        slv.setOption("check-proofs", "true")
    parser = cvc5.InputParser(slv)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, smt2_str, "core.smt2")
    sm = parser.getSymbolManager()
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        cmd.invoke(slv, sm)
    res = slv.checkSat()
    dt = time.perf_counter() - t0
    proof_str = None
    if res.isUnsat() and check_proofs:
        try:
            proofs = slv.getProof()
            proof_str = f"proofs_count={len(proofs)}"
        except Exception as e:
            proof_str = f"proof_err={e}"
    return str(res), dt, proof_str


def minimize_core_z3(m: int, mode: str, source_encoding: str, clauses: list[tuple[int, ...]]):
    """Extract Z3 UNSAT core in source_encoding using assert_and_track."""
    t0 = time.perf_counter()
    C, cons = build_split_z3_independent(m, mode, source_encoding, source_encoding, include_self=False, clauses=[])
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.add(cons)
    trks = {}
    for idx, a in enumerate(clauses):
        p = z3.Bool(f"t_{idx}")
        trks[p] = a
        s.assert_and_track(bad_clause_z3(C, a, include_self=False), p)
    res = s.check()
    assert res == z3.unsat, f"Expected UNSAT during core extraction, got {res}"
    core = [trks[p] for p in s.unsat_core()]
    print(f"Core minimized ({mode}): {len(clauses)} -> {len(core)} in {time.perf_counter()-t0:.2f}s")
    return core


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("json_file")
    parser.add_argument("--mode", default=None)
    parser.add_argument("--src-enc", default=None)
    parser.add_argument("--minimize", action="store_true")
    parser.add_argument("--save-smt2", default=None)
    parser.add_argument("--skip-cvc5", action="store_true")
    args = parser.parse_args()

    with open(args.json_file) as f:
        data = json.load(f)
    m = data["m"]
    mode = args.mode or data.get("mode", "full")
    if mode == "full" and data.get("disjoint_argmins") is False:
        mode = "general"
    source_encoding = args.src_enc or data.get("encoding", "alt")
    raw_clauses = data.get("core") or data.get("clauses")
    clauses = [tuple(a) for a in raw_clauses]
    for a in clauses:
        assert len(a) == m and all(x in (0, 1, 2) for x in a)

    if args.minimize:
        clauses = minimize_core_z3(m, mode, source_encoding, clauses)
        out_core_path = args.json_file.replace(".json", "_core.json")
        with open(out_core_path, "w") as f:
            json.dump({"m": m, "mode": mode, "encoding": source_encoding, "core_size": len(clauses), "core": [list(a) for a in clauses]}, f, indent=2)
        print(f"Saved minimized core to {out_core_path}")

    # Verify Encoding 1: Zhang canonical (unit row sums, increasing cols, unpruned j!=i)
    r1, t1, smt2_z = verify_with_z3(m, mode, "zhang", source_encoding, include_self=False, clauses=clauses, arith_solver=2)
    print(f"[Z3 arith=2 | Zhang enc (unit sum, inc cols, j!=i)] {r1} in {t1:.3f}s")
    assert r1 == "unsat", f"Zhang encoding failed: {r1}"

    # Verify Encoding 2: Alt canonical (positive row sums, decreasing cols, unpruned include_self=True)
    r2, t2, smt2_a = verify_with_z3(m, mode, "alt", source_encoding, include_self=True, clauses=clauses, arith_solver=6)
    print(f"[Z3 arith=6 | Alt enc (pos sum, dec cols, inc self)] {r2} in {t2:.3f}s")
    assert r2 == "unsat", f"Alt encoding failed: {r2}"

    if args.save_smt2:
        with open(args.save_smt2, "w") as f:
            f.write(smt2_z + "\n(check-sat)\n")
        print(f"Saved SMT2 to {args.save_smt2}")

    if not args.skip_cvc5:
        rc1, tc1, pc1 = verify_with_cvc5_smt2(smt2_z, check_proofs=True)
        print(f"[cvc5 + check-proofs | Zhang enc] {rc1} in {tc1:.3f}s ({pc1})")
        assert rc1 == "unsat", f"cvc5 failed on Zhang enc: {rc1}"

        rc2, tc2, pc2 = verify_with_cvc5_smt2(smt2_a, check_proofs=True)
        print(f"[cvc5 + check-proofs | Alt enc]   {rc2} in {tc2:.3f}s ({pc2})")
        assert rc2 == "unsat", f"cvc5 failed on Alt enc: {rc2}"
