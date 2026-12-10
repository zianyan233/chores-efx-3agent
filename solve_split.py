import json
import multiprocessing as mp
import os
import sys
import time
import z3
from efx_common import (
    bad_clause_pruned,
    build_canonical_constraints,
    decode_alloc,
    find_efx_for_matrix,
    is_efx_exact,
    model_to_fractions_safe,
)


def clause_lit_weight(a):
    bundles = ([], [], [])
    for g, o in enumerate(a):
        bundles[o].append(g)
    w = 0
    for i in range(3):
        Xi = bundles[i]
        if len(Xi) <= 1:
            continue
        if i in Xi:
            w += 2
        elif i == 0:
            rem = [g for g in Xi if g >= 3]
            cands = len([g for g in Xi if g < 3]) + (1 if rem else 0)
            w += 2 * cands
        else:
            w += 2 * len(Xi)
    return w


def build_split_constraints(m: int, mode: str):
    """
    Exact canonical splits (all sound in encoding='alt'):
    - 'full': alt + diag_sort
    - 'unique': alt + diag_sort + c_ii < c_ig for all i, g!=i
    - 'unique_le': unique + c_{01} <= c_{02}
    - 'unique_gt': unique + c_{01} > c_{02}
    - 'tie': alt WITHOUT diag_sort + c_{0,m-1} == c_{00}, c_{11} < c_{1,m-1}, c_{22} < c_{2,m-1}
    - 'tie_2': tie + c_{0,m-2} > c_{00} (so c_{0g} > c_{00} for all 3<=g<=m-2)
    - 'tie_3plus': tie + c_{0,m-2} == c_{00}, c_{11} < c_{1,m-2}, c_{22} < c_{2,m-2}
    """
    if mode == "full":
        return build_canonical_constraints(m, disjoint_argmins=True, encoding="alt", agent_diag_sort=True)
    elif mode in ("unique", "unique_le", "unique_gt"):
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding="alt", agent_diag_sort=True)
        for i in range(3):
            for g in range(m):
                if g != i:
                    cons.append(C[i][i] < C[i][g])
        if mode == "unique_le":
            cons.append(C[0][1] <= C[0][2])
        elif mode == "unique_gt":
            cons.append(C[0][1] > C[0][2])
        return C, cons
    elif mode in ("tie", "tie_2", "tie_3plus"):
        C, cons = build_canonical_constraints(m, disjoint_argmins=True, encoding="alt", agent_diag_sort=False)
        cons.append(C[0][m - 1] == C[0][0])
        cons.append(C[1][1] < C[1][m - 1])
        cons.append(C[2][2] < C[2][m - 1])
        if mode == "tie_2":
            cons.append(C[0][m - 2] > C[0][0])
            for g in range(3, m - 2):
                cons.append(C[0][0] < C[0][g])
        elif mode == "tie_3plus":
            cons.append(C[0][m - 2] == C[0][0])
            cons.append(C[1][1] < C[1][m - 2])
            cons.append(C[2][2] < C[2][m - 2])
        return C, cons
    else:
        raise ValueError(mode)


def run_cegis_fast(
    m: int,
    mode: str,
    top_k: int = 2,
    timeout_s: float = 3600.0,
    ckpt_path: str | None = None,
):
    t0 = time.perf_counter()
    C, cons = build_split_constraints(m, mode)
    s = z3.SolverFor("QF_LRA")
    s.set("arith.solver", 2)
    s.set("smt.delay_units", True)
    s.add(cons)

    added_set = set()
    added_list = []

    if ckpt_path and os.path.exists(ckpt_path):
        try:
            with open(ckpt_path) as f:
                prev = json.load(f)
            if prev.get("status") == "unsat":
                print(f"[m={m} {mode}] Already UNSAT in {ckpt_path}!", flush=True)
                return prev
            for a_lst in prev.get("clauses", []):
                a = tuple(a_lst)
                if a not in added_set:
                    added_set.add(a)
                    added_list.append(a)
                    s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
            if added_list:
                print(f"[m={m} {mode}] Resumed {len(added_list)} clauses from {ckpt_path}", flush=True)
        except Exception as e:
            print(f"[m={m} {mode}] Warning resuming {ckpt_path}: {e}", flush=True)

    iters = 0
    z3_time = 0.0
    oracle_time = 0.0
    while True:
        elapsed = time.perf_counter() - t0
        if elapsed > timeout_s:
            if ckpt_path:
                with open(ckpt_path, "w") as f:
                    json.dump({"status": "timeout", "m": m, "mode": mode, "clauses": [list(a) for a in added_list], "elapsed": elapsed}, f)
            print(f"[m={m} {mode}] TIMEOUT at {iters} iters, {len(added_list)} clauses, {elapsed:.1f}s", flush=True)
            return {"status": "timeout", "m": m, "mode": mode, "clauses": len(added_list), "elapsed": elapsed}

        tz0 = time.perf_counter()
        res = s.check()
        z3_time += time.perf_counter() - tz0

        if res == z3.unsat:
            dt = time.perf_counter() - t0
            print(f"[m={m} {mode}] UNSAT in {iters} iters, {len(added_list)} clauses, total={dt:.3f}s (z3={z3_time:.3f}s, oracle={oracle_time:.3f}s)", flush=True)
            out = {
                "status": "unsat",
                "m": m,
                "mode": mode,
                "iters": iters,
                "num_clauses": len(added_list),
                "total_s": dt,
                "z3_s": z3_time,
                "oracle_s": oracle_time,
                "clauses": [list(a) for a in added_list],
            }
            if ckpt_path:
                with open(ckpt_path, "w") as f:
                    json.dump(out, f)
            return out

        assert res == z3.sat, f"Unexpected {res}: {s.reason_unknown()}"
        mat = model_to_fractions_safe(s.model(), C)
        to0 = time.perf_counter()
        pool, num_efx, _ = find_efx_for_matrix(mat, max_k=128)
        oracle_time += time.perf_counter() - to0

        if not pool:
            for code in range(3**m):
                a = decode_alloc(code, m)
                if is_efx_exact(mat, a):
                    pool = [a]
                    break
            if not pool:
                print(f"[m={m} {mode}] COUNTEREXAMPLE FOUND!", flush=True)
                out = {"status": "counterexample", "m": m, "mode": mode, "matrix": [[str(x) for x in r] for r in mat]}
                if ckpt_path:
                    with open(ckpt_path, "w") as f:
                        json.dump(out, f)
                return out

        fresh = [a for a in pool if a not in added_set]
        if not fresh:
            raise RuntimeError("No fresh allocs on SAT model!")
        fresh.sort(key=clause_lit_weight)
        chosen = fresh[:top_k]
        for a in chosen:
            added_set.add(a)
            added_list.append(a)
            s.add(bad_clause_pruned(C, a, disjoint_argmins=True, encoding="alt"))
        iters += 1
        if ckpt_path and iters % 50 == 0:
            with open(ckpt_path, "w") as f:
                json.dump({"status": "running", "m": m, "mode": mode, "iters": iters, "clauses": [list(a) for a in added_list], "elapsed": time.perf_counter() - t0}, f)
        if iters <= 5 or iters % 50 == 0:
            print(f"  [m={m} {mode}] iter {iters:4d}: clauses={len(added_list):4d}, model_efx={num_efx}, z3={z3_time:.2f}s", flush=True)


if __name__ == "__main__":
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    modes = sys.argv[2:] if len(sys.argv) > 2 else ["unique_le", "unique_gt", "tie_2", "tie_3plus"]
    if len(modes) == 1:
        run_cegis_fast(m, modes[0], top_k=2, timeout_s=7200.0, ckpt_path=f"m{m}_{modes[0]}_ckpt.json")
    else:
        with mp.Pool(len(modes)) as p:
            p.starmap(run_cegis_fast, [(m, md, 2, 7200.0, f"m{m}_{md}_ckpt.json") for md in modes])
