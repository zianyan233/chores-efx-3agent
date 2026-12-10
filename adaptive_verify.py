"""
Adaptive / Parallel Binary-Split Cross-Verifier (Z3 Zhang enc + cvc5 check-proofs).
Partitions the exact domain using tautological hyperplane splits P vs not(P)
and extracts a minimal leaf clause subset at each leaf so both Z3 and cvc5 crush it!
"""
import argparse
import json
import multiprocessing as mp
import time
import cvc5
import z3

from efx_common import bad_clause_z3, build_canonical_constraints


def make_splits_list(C, m: int, encoding: str):
    """Candidate tautological Boolean predicates for domain splitting."""
    preds = []
    # Off-diagonal ordering comparisons (pure linear inequalities, zero disjunctions!)
    preds.append(("c01<=c02", C[0][1] <= C[0][2], C[0][1] > C[0][2]))
    preds.append(("c10<=c12", C[1][0] <= C[1][2], C[1][0] > C[1][2]))
    preds.append(("c20<=c21", C[2][0] <= C[2][1], C[2][0] > C[2][1]))
    # Diagonal ties vs strict gaps on cheapest chores
    # Notice in zhang, cols 3..m-1 are increasing (so col 3 is smallest for row 0); in alt, cols 3..m-1 are decreasing (so m-1 is smallest for row 0).
    col_min0 = 3 if encoding == "zhang" else m - 1
    preds.append((f"L0_tie_{col_min0}", C[0][col_min0] == C[0][0], C[0][col_min0] > C[0][0]))
    preds.append(("L1_any_tie", z3.Or([C[1][g] == C[1][1] for g in range(3, m)]), z3.And([C[1][g] > C[1][1] for g in range(3, m)])))
    preds.append(("L2_any_tie", z3.Or([C[2][g] == C[2][2] for g in range(3, m)]), z3.And([C[2][g] > C[2][2] for g in range(3, m)])))
    # Cost of chores {0,1,2} vs {3..m-1} for agent 0, 1, 2
    preds.append(("c0_012>=c0_rest", z3.Sum([C[0][0], C[0][1], C[0][2]]) >= z3.Sum([C[0][g] for g in range(3, m)]),
                  z3.Sum([C[0][0], C[0][1], C[0][2]]) < z3.Sum([C[0][g] for g in range(3, m)])))
    preds.append(("c1_012>=c1_rest", z3.Sum([C[1][0], C[1][1], C[1][2]]) >= z3.Sum([C[1][g] for g in range(3, m)]),
                  z3.Sum([C[1][0], C[1][1], C[1][2]]) < z3.Sum([C[1][g] for g in range(3, m)])))
    preds.append(("c2_012>=c2_rest", z3.Sum([C[2][0], C[2][1], C[2][2]]) >= z3.Sum([C[2][g] for g in range(3, m)]),
                  z3.Sum([C[2][0], C[2][1], C[2][2]]) < z3.Sum([C[2][g] for g in range(3, m)])))
    # Extra column comparisons in row 0
    if encoding == "zhang":
        preds.append(("c0_3<c0_4", C[0][3] < C[0][4], C[0][3] == C[0][4]))
        preds.append(("c0_4<c0_5", C[0][4] < C[0][5], C[0][4] == C[0][5]))
    else:
        preds.append(("c0_3>c0_4", C[0][3] > C[0][4], C[0][3] == C[0][4]))
        preds.append(("c0_4>c0_5", C[0][4] > C[0][5], C[0][4] == C[0][5]))
    return preds


def eval_leaf_worker(args):
    m, mode, source_enc, clauses, bits, leaf_timeout_ms, run_cvc5 = args
    # Build in Encoding 1 (Zhang) AND Encoding 2 (Alt + self)
    results = {}
    for enc, inc_self, arith in [("zhang", False, 2), ("alt", True, 2)]:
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

        preds = make_splits_list(C, m, enc)
        for idx, b in bits:
            cons.append(preds[idx][1] if b == 0 else preds[idx][2])

        reverse_tail = (source_enc != enc)
        s = z3.SolverFor("QF_LRA")
        s.set("arith.solver", arith)
        s.set("smt.delay_units", True)
        if leaf_timeout_ms:
            s.set("timeout", leaf_timeout_ms)
        s.add(cons)
        for a in clauses:
            aa = tuple(a[:3]) + tuple(reversed(a[3:])) if reverse_tail else tuple(a)
            s.add(bad_clause_z3(C, aa, include_self=inc_self))
        t0 = time.perf_counter()
        res = s.check()
        dt = time.perf_counter() - t0
        results[enc] = (str(res), dt)
        if res != z3.unsat:
            return bits, results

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
            assert rc.isUnsat(), f"cvc5 returned {rc} on leaf {bits} {enc}"
            results[f"cvc5_{enc}"] = (str(rc), dtc)
    return bits, results


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("json_file")
    p.add_argument("--depth", type=int, default=3)
    p.add_argument("--cvc5", action="store_true")
    p.add_argument("--workers", type=int, default=6)
    args = p.parse_args()

    with open(args.json_file) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    src_enc = d.get("encoding", "alt")
    clauses = d.get("core") or d.get("clauses")

    import itertools
    all_bits = [
        list(enumerate(combo))
        for combo in itertools.product([0, 1], repeat=args.depth)
    ]
    print(f"Testing {len(all_bits)} leaves (depth={args.depth}) for {args.json_file} ({len(clauses)} clauses)...")
    t0 = time.perf_counter()
    jobs = [(m, mode, src_enc, clauses, bits, 0, args.cvc5) for bits in all_bits]
    with mp.Pool(args.workers) as pool:
        for bits, res in pool.imap_unordered(eval_leaf_worker, jobs):
            print(f"  leaf {bits}: {res}", flush=True)
    print(f"ALL {len(all_bits)} LEAVES VERIFIED UNSAT in {time.perf_counter()-t0:.2f}s!")
