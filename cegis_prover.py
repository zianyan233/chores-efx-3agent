import argparse
import json
import os
import time
import z3

from efx_common import (
    bad_clause_pruned,
    bad_clause_z3,
    build_canonical_constraints,
    encode_alloc,
    find_efx_for_matrix,
    is_efx_exact,
    model_to_fractions_safe,
)


def make_solver(logic="QF_LRA", arith_solver=None, phase_sel=None, random_seed=1):
    if logic:
        s = z3.SolverFor(logic)
    else:
        s = z3.Solver()
    if arith_solver is not None:
        s.set("arith.solver", arith_solver)
    if phase_sel is not None:
        s.set("smt.phase_selection", phase_sel)
    s.set("random_seed", random_seed)
    return s


def pick_diverse_allocs(C_frac, verified_pool, max_add: int):
    """Pick up to max_add allocations, preferring highest slack + diverse occupancies."""
    if len(verified_pool) <= max_add:
        return verified_pool
    chosen = [verified_pool[0]]
    seen_occ = {tuple(sorted([verified_pool[0].count(0), verified_pool[0].count(1), verified_pool[0].count(2)]))}
    for a in verified_pool[1:]:
        if len(chosen) >= max_add:
            break
        occ = tuple(sorted([a.count(0), a.count(1), a.count(2)]))
        if occ not in seen_occ:
            seen_occ.add(occ)
            chosen.append(a)
    for a in verified_pool[1:]:
        if len(chosen) >= max_add:
            break
        if a not in chosen:
            chosen.append(a)
    return chosen


def run_cegis(
    m: int,
    disjoint_argmins: bool,
    encoding: str = "zhang",
    agent_diag_sort: bool = False,
    prune: bool = False,
    top_k: int = 1,
    diverse: bool = False,
    logic: str = "QF_LRA",
    arith_solver: int | None = None,
    phase_sel: int | None = None,
    timeout_s: float = 600.0,
    minimize_core: bool = True,
    verbose: bool = True,
):
    t0 = time.perf_counter()
    C_vars, cons = build_canonical_constraints(
        m=m,
        disjoint_argmins=disjoint_argmins,
        encoding=encoding,
        agent_diag_sort=agent_diag_sort,
    )
    s = make_solver(logic=logic, arith_solver=arith_solver, phase_sel=phase_sel)
    s.add(cons)

    def make_clause(a):
        if prune and disjoint_argmins:
            return bad_clause_pruned(C_vars, a, disjoint_argmins=True, encoding=encoding)
        return bad_clause_z3(C_vars, a)

    added_set: set[tuple[int, ...]] = set()
    added_list: list[tuple[int, ...]] = []
    iters = 0
    z3_time = 0.0
    oracle_time = 0.0

    while True:
        elapsed = time.perf_counter() - t0
        if elapsed > timeout_s:
            return {"status": "timeout", "iters": iters, "clauses": len(added_list), "elapsed": elapsed}

        tz0 = time.perf_counter()
        res = s.check()
        tz1 = time.perf_counter()
        z3_time += tz1 - tz0

        if res == z3.unsat:
            total_cegis = time.perf_counter() - t0
            if verbose:
                print(
                    f"[m={m} dis={disjoint_argmins} enc={encoding} diag={agent_diag_sort} k={top_k}] "
                    f"UNSAT in {iters} iters, {len(added_list)} clauses, "
                    f"total={total_cegis:.3f}s (z3={z3_time:.3f}s, oracle={oracle_time:.3f}s)"
                )
            core_list = added_list
            if minimize_core:
                core_list = extract_unsat_core(
                    m, disjoint_argmins, encoding, agent_diag_sort, added_list, arith_solver=arith_solver, prune=prune, verbose=verbose
                )
            return {
                "status": "unsat",
                "m": m,
                "disjoint_argmins": disjoint_argmins,
                "encoding": encoding,
                "agent_diag_sort": agent_diag_sort,
                "prune": prune,
                "iters": iters,
                "cegis_clauses": len(added_list),
                "core_size": len(core_list),
                "total_s": total_cegis,
                "z3_s": z3_time,
                "oracle_s": oracle_time,
                "core": [list(a) for a in core_list],
            }
        elif res == z3.unknown:
            return {
                "status": "unknown",
                "reason": s.reason_unknown(),
                "iters": iters,
                "clauses": len(added_list),
                "elapsed": time.perf_counter() - t0,
            }

        model = s.model()
        C_frac = model_to_fractions_safe(model, C_vars)

        to0 = time.perf_counter()
        pool_size = max(top_k * 8, 64) if diverse else max(top_k, 16)
        verified_pool, num_efx, exact_used = find_efx_for_matrix(C_frac, max_k=pool_size)
        to1 = time.perf_counter()
        oracle_time += to1 - to0

        if not verified_pool:
            # Exhaustive check in exact Python Fraction just in case!
            print("WARNING: No EFX found by fast oracle! Running pure Fraction exhaustive check...")
            from efx_common import decode_alloc
            for code in range(3**m):
                a = decode_alloc(code, m)
                if is_efx_exact(C_frac, a):
                    verified_pool = [a]
                    break
            if not verified_pool:
                print("COUNTEREXAMPLE FOUND!")
                return {
                    "status": "counterexample",
                    "matrix": [[str(x) for x in row] for row in C_frac],
                    "iters": iters,
                    "clauses": len(added_list),
                }

        # Filter out any already-added allocations (shouldn't happen unless solver bug)
        fresh = [a for a in verified_pool if a not in added_set]
        if not fresh:
            raise RuntimeError("Oracle returned only already-added allocations on SAT model! Clause bug!")

        if diverse:
            to_add = pick_diverse_allocs(C_frac, fresh, top_k)
        else:
            to_add = fresh[:top_k]

        for a in to_add:
            added_set.add(a)
            added_list.append(a)
            s.add(make_clause(a))

        iters += 1
        if verbose and (iters <= 10 or iters % 25 == 0):
            print(
                f"  iter {iters:4d}: total_clauses={len(added_list):4d}, "
                f"model_efx={num_efx}, z3={z3_time:.2f}s, oracle={oracle_time:.3f}s"
            )


def extract_unsat_core(
    m: int,
    disjoint_argmins: bool,
    encoding: str,
    agent_diag_sort: bool,
    alloc_list: list[tuple[int, ...]],
    arith_solver: int | None = None,
    prune: bool = False,
    greedy_minimize: bool = False,
    verbose: bool = True,
):
    t0 = time.perf_counter()
    C_vars, cons = build_canonical_constraints(
        m=m,
        disjoint_argmins=disjoint_argmins,
        encoding=encoding,
        agent_diag_sort=agent_diag_sort,
    )
    s = make_solver(logic="QF_LRA", arith_solver=arith_solver)
    s.add(cons)
    trackers = []
    tracker_to_alloc = {}
    for idx, a in enumerate(alloc_list):
        p = z3.Bool(f"trk_{idx}")
        trackers.append(p)
        tracker_to_alloc[p] = a
        cl = bad_clause_pruned(C_vars, a, disjoint_argmins=True, encoding=encoding) if (prune and disjoint_argmins) else bad_clause_z3(C_vars, a)
        s.assert_and_track(cl, p)

    res = s.check()
    assert res == z3.unsat, f"Expected UNSAT during core extraction, got {res}"
    raw_core = s.unsat_core()
    core = [tracker_to_alloc[p] for p in raw_core]
    if verbose:
        print(
            f"  UNSAT core extracted: {len(alloc_list)} -> {len(core)} clauses in {time.perf_counter()-t0:.3f}s"
        )
    if greedy_minimize and len(core) <= 250:
        tg0 = time.perf_counter()
        cur = list(core)
        i = 0
        while i < len(cur):
            trial = cur[:i] + cur[i + 1 :]
            st = make_solver(logic="QF_LRA", arith_solver=arith_solver)
            st.add(cons)
            for a in trial:
                st.add(bad_clause_z3(C_vars, a))
            if st.check() == z3.unsat:
                cur = trial
            else:
                i += 1
        if verbose:
            print(f"  Greedy MUS minimized: {len(core)} -> {len(cur)} clauses in {time.perf_counter()-tg0:.3f}s")
        core = cur
    return core


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--m", type=int, required=True)
    parser.add_argument("--disjoint", action="store_true")
    parser.add_argument("--encoding", choices=["zhang", "alt"], default="zhang")
    parser.add_argument("--diag-sort", action="store_true")
    parser.add_argument("--prune", action="store_true")
    parser.add_argument("--top-k", type=int, default=1)
    parser.add_argument("--diverse", action="store_true")
    parser.add_argument("--logic", type=str, default="QF_LRA")
    parser.add_argument("--arith-solver", type=int, default=None)
    parser.add_argument("--phase-sel", type=int, default=None)
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument("--no-core", action="store_true")
    parser.add_argument("--save", type=str, default=None)
    args = parser.parse_args()

    res = run_cegis(
        m=args.m,
        disjoint_argmins=args.disjoint,
        encoding=args.encoding,
        agent_diag_sort=args.diag_sort,
        prune=args.prune,
        top_k=args.top_k,
        diverse=args.diverse,
        logic=args.logic if args.logic != "none" else None,
        arith_solver=args.arith_solver,
        phase_sel=args.phase_sel,
        timeout_s=args.timeout,
        minimize_core=not args.no_core,
    )
    if args.save:
        with open(args.save, "w") as f:
            json.dump(res, f, indent=2)
        print(f"Saved result to {args.save}")
