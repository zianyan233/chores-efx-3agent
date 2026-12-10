#!/usr/bin/env python3
"""
Exact Python fractions.Fraction Branch-and-Bound Verifier for Track 3.
100% exact integer / rational arithmetic (zero floating-point comparisons).
Verifies:
  1. Target 3A: Qin et al. (arXiv:2611.07468) 4x10 instance = 10000001 / 9069653.
  2. Target 3A: Discovered lower-bound instances (full precision & clean small-integer).
  3. Target 3B: Tightest n=3, m in {9,10,11,12} instances admit exact 1-EFX allocations.
"""

from fractions import Fraction
import math
import time
from typing import List, Optional, Tuple


INF_NUM = 10**30


def efx_ratio_exact(C: List[List[int]], assign: List[int], strict_efx0: bool = True) -> Optional[Fraction]:
    """
    Compute exact max(1, max_{i:|X_i|>=2, j!=i} (c_i(X_i) - min_{g in X_i} c_i(g)) / c_i(X_j)).
    Returns None for +infinity (denominator == 0 with positive numerator).
    """
    n = len(C)
    m = len(C[0])
    bundles = [[] for _ in range(n)]
    for g, owner in enumerate(assign):
        bundles[owner].append(g)

    worst = Fraction(1, 1)
    for i in range(n):
        if len(bundles[i]) < 2:
            continue
        ci_Xi = sum(C[i][g] for g in bundles[i])
        if strict_efx0:
            rem_min = min(C[i][g] for g in bundles[i])
        else:
            pos = [C[i][g] for g in bundles[i] if C[i][g] > 0]
            if not pos:
                continue
            rem_min = min(pos)
        num = ci_Xi - rem_min
        if num <= 0:
            continue
        for j in range(n):
            if j == i:
                continue
            den = sum(C[i][g] for g in bundles[j])
            if den == 0:
                return None
            r = Fraction(num, den)
            if r > worst:
                worst = r
    return worst


def _compositions(k: int, n: int) -> List[Tuple[int, ...]]:
    """All tuples of n non-negative integers summing to k."""
    if n == 1:
        return [(k,)]
    res = []
    for x in range(k + 1):
        for rest in _compositions(k - x, n - 1):
            res.append((x,) + rest)
    return res


def exact_opt_efx_fraction(
    C: List[List[int]],
    strict_efx0: bool = True,
    cutoff: Optional[Fraction] = None,
    seed_assign: Optional[List[int]] = None,
) -> Tuple[Optional[Fraction], List[int], int]:
    """
    100% exact Fraction branch-and-bound over all allocations (exploiting identical
    chore columns and identical agent rows safely via canonical lexicographical breaking).
    If cutoff is given and opt_alpha <= cutoff, may stop early returning the witness <= cutoff.
    Returns (opt_alpha, witness_assign, nodes_visited).
    """
    n = len(C)
    m = len(C[0])
    assert all(len(row) == m for row in C)
    if strict_efx0:
        for row in C:
            for v in row:
                assert v >= 0

    # Group identical chore columns
    col_map = {}
    col_groups = []  # list of (col_tuple, [orig_indices])
    for g in range(m):
        col = tuple(C[i][g] for i in range(n))
        if col not in col_map:
            col_map[col] = len(col_groups)
            col_groups.append((col, [g]))
        else:
            col_groups[col_map[col]][1].append(g)

    # Sort chore types by descending average cost (strong pruning early)
    col_groups.sort(key=lambda item: (-sum(item[0]), -max(item[0])))
    T = len(col_groups)
    mults = [len(idxs) for _, idxs in col_groups]

    # Identify identical agent rows (only adjacent identical groups for clean canonical breaking)
    row_blocks = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and C[j] == C[i]:
            j += 1
        row_blocks.append((i, j))
        i = j

    # Precompute suffix remaining sums per agent
    suffix_rem = [[0] * (T + 1) for _ in range(n)]
    for t in range(T - 1, -1, -1):
        col_vec = col_groups[t][0]
        cnt = mults[t]
        for a in range(n):
            suffix_rem[a][t] = suffix_rem[a][t + 1] + cnt * col_vec[a]

    # Heuristic upper bound (LPT + random swap local search) to seed best_alpha
    best_alpha: Optional[Fraction] = None
    best_assign: List[int] = [0] * m

    def try_candidate(assign: List[int]):
        nonlocal best_alpha, best_assign
        r = efx_ratio_exact(C, assign, strict_efx0=strict_efx0)
        if r is not None and (best_alpha is None or r < best_alpha):
            best_alpha = r
            best_assign = list(assign)

    if seed_assign is not None:
        try_candidate(seed_assign)

    # Greedy LPT heuristic
    order_g = sorted(range(m), key=lambda g: -sum(C[a][g] for a in range(n)))
    gr_assign = [0] * m
    loads = [0] * n
    for g in order_g:
        a_best = min(range(n), key=lambda a: (loads[a] + C[a][g], C[a][g]))
        gr_assign[g] = a_best
        loads[a_best] += C[a][g]
    try_candidate(gr_assign)

    if cutoff is not None and best_alpha is not None and best_alpha <= cutoff:
        return best_alpha, best_assign, 0

    comps_per_t = [_compositions(mults[t], n) for t in range(T)]

    # State arrays for DFS
    b_sum = [[0] * n for _ in range(n)]  # b_sum[observer_i][holder_j]
    b_cnt = [0] * n
    b_min = [10**30] * n
    # For canonical symmetry breaking across identical agent rows in [lo, hi):
    # Track tuple of counts assigned so far to agent j
    agent_type_vec = [[] for _ in range(n)]

    nodes = 0
    stop_now = False

    def expand_counts(t_counts: List[Tuple[int, ...]]) -> List[int]:
        out = [0] * m
        for t in range(T):
            idxs = col_groups[t][1]
            vec = t_counts[t]
            pos = 0
            for j in range(n):
                for _ in range(vec[j]):
                    out[idxs[pos]] = j
                    pos += 1
        return out

    chosen_vecs: List[Optional[Tuple[int, ...]]] = [None] * T

    def can_prune(t_next: int) -> bool:
        lim = best_alpha
        if cutoff is not None and (lim is None or cutoff < lim):
            # Search stops if we find <= cutoff; wait: to PROVE opt > cutoff,
            # we only need to prune branches provably > cutoff (or >= best_alpha)!
            pass
        if lim is None:
            return False
        # Strict inequality: we want strictly < lim if best_alpha is set,
        # OR <= cutoff if best_alpha is cutoff?
        # Safe: prune iff every completion provably has ratio >= best_alpha (if no cutoff)
        # Wait: if cutoff is set and best_alpha > cutoff (or None), we want to find <= cutoff
        # or prove all >= cutoff... Wait: safest & simplest:
        # Compare strictly against target_lim = best_alpha when best_alpha is not None.
        # Only prune if EVERY completion has exact ratio >= best_alpha!
        p_num = lim.numerator
        p_den = lim.denominator

        for i in range(n):
            if b_cnt[i] < 2:
                continue
            rem = suffix_rem[i][t_next]
            num_lb = b_sum[i][i] - b_min[i]
            if num_lb <= 0:
                continue
            if p_num <= p_den:
                # lim <= 1: we need num_lb / final_j < p_num / p_den -> final_j > num_lb * p_den / p_num
                pass
            # Any completion requires every j != i to satisfy:
            # num_lb / final_sum[i][j] < p_num / p_den  (strictly better than best_alpha!)
            # => final_sum[i][j] > (num_lb * p_den) / p_num
            # => integer lower bound req = (num_lb * p_den) // p_num + 1
            req = (num_lb * p_den) // p_num + 1
            needed = 0
            for j in range(n):
                if j != i and b_sum[i][j] < req:
                    needed += req - b_sum[i][j]
                    if needed > rem:
                        return True
        return False

    def dfs(t: int):
        nonlocal best_alpha, best_assign, nodes, stop_now
        if stop_now:
            return
        nodes += 1
        if t == T:
            assign = expand_counts(chosen_vecs)  # type: ignore
            r = efx_ratio_exact(C, assign, strict_efx0=strict_efx0)
            if r is not None and (best_alpha is None or r < best_alpha):
                best_alpha = r
                best_assign = assign
                if cutoff is not None and best_alpha <= cutoff:
                    stop_now = True
            return

        if can_prune(t):
            return

        col_vec = col_groups[t][0]
        # Canonical check: if an agent block [lo, hi) has ALL identical partial vectors before t,
        # require non-decreasing vec[lo] <= vec[lo+1] ... ONLY among agents tied so far!
        tied_pairs = []
        for lo, hi in row_blocks:
            for a in range(lo, hi - 1):
                if agent_type_vec[a] == agent_type_vec[a + 1]:
                    tied_pairs.append((a, a + 1))

        for vec in comps_per_t[t]:
            # Symmetry breaking on tied identical agents
            sym_ok = True
            for a, b in tied_pairs:
                if vec[a] > vec[b]:
                    sym_ok = False
                    break
            if not sym_ok:
                continue

            # Apply vec
            saved_min = b_min[:]
            for j in range(n):
                cnt_j = vec[j]
                agent_type_vec[j].append(cnt_j)
                if cnt_j > 0:
                    b_cnt[j] += cnt_j
                    for i in range(n):
                        b_sum[i][j] += cnt_j * col_vec[i]
                    if strict_efx0:
                        if col_vec[j] < b_min[j]:
                            b_min[j] = col_vec[j]
                    else:
                        if col_vec[j] > 0 and col_vec[j] < b_min[j]:
                            b_min[j] = col_vec[j]

            chosen_vecs[t] = vec
            dfs(t + 1)

            # Undo vec
            b_min[:] = saved_min
            for j in range(n):
                agent_type_vec[j].pop()
                cnt_j = vec[j]
                if cnt_j > 0:
                    b_cnt[j] -= cnt_j
                    for i in range(n):
                        b_sum[i][j] -= cnt_j * col_vec[i]
            if stop_now:
                return

    dfs(0)
    return best_alpha, best_assign, nodes


def check_instance(name: str, C: List[List[int]], expected_alpha: Optional[Fraction] = None):
    t0 = time.perf_counter()
    opt, assign, nodes = exact_opt_efx_fraction(C, strict_efx0=True)
    dt = time.perf_counter() - t0
    assert opt is not None
    ver_r = efx_ratio_exact(C, assign, strict_efx0=True)
    assert ver_r == opt
    print(f"[{name}] n={len(C)} m={len(C[0])} | exact opt_alpha = {opt.numerator}/{opt.denominator} = {float(opt):.12f} | nodes={nodes} | {dt:.3f}s")
    print(f"   witness assign: {assign}")
    if expected_alpha is not None:
        assert opt == expected_alpha, f"MISMATCH: expected {expected_alpha}, got {opt}"
        print(f"   MATCHED expected exact Fraction {expected_alpha.numerator}/{expected_alpha.denominator}!")
    return opt, assign


def exp_2type(n0: int, n1: int, mults: List[int], r0: List[int], r1: List[int]) -> List[List[int]]:
    row0, row1 = [], []
    for k, u, v in zip(mults, r0, r1):
        row0 += [u] * k
        row1 += [v] * k
    return [row0[:] for _ in range(n0)] + [row1[:] for _ in range(n1)]


if __name__ == "__main__":
    print("=== TARGET 3A: EXACT PYTHON Fraction VERIFICATION ===")
    # 1. Qin et al. (arXiv:2611.07468) 4x10 exact + compressed rationalizations
    B, e, a, b, c = 10000001, 1, 1025785, 7018082, 6269720
    check_instance(
        "Qin_et_al_4x10",
        exp_2type(2, 2, [3, 1, 2, 2, 1, 1], [B, c, b, a, e, b], [B, c, a, b, b, e]),
        expected_alpha=Fraction(10000001, 9069653),
    )
    check_instance(
        "Qin_compressed_150",
        exp_2type(2, 2, [3, 1, 2, 2, 1, 1], [150, 94, 105, 15, 1, 105], [150, 94, 15, 105, 105, 1]),
        expected_alpha=Fraction(11, 10),
    )
    check_instance(
        "Qin_compressed_500",
        exp_2type(2, 2, [3, 1, 2, 2, 1, 1], [500, 313, 351, 51, 1, 351], [500, 313, 51, 351, 351, 1]),
        expected_alpha=Fraction(250, 227),
    )
    check_instance(
        "Qin_compressed_2000",
        exp_2type(2, 2, [3, 1, 2, 2, 1, 1], [2000, 1253, 1403, 205, 1, 1403], [2000, 1253, 205, 1403, 1403, 1]),
        expected_alpha=Fraction(1328, 1205),
    )
    check_instance(
        "ColdStart_4x10_sm24",
        exp_2type(
            2, 2, [2, 2, 1, 1, 3, 1],
            [1068249, 7325807, 1, 7326030, 10433297, 6539649],
            [7325807, 1068249, 7326030, 1, 10433297, 6539649],
        ),
        expected_alpha=Fraction(1643078, 1490471),
    )

    # 2. 4-agent m=11 and m=12 (2+2)
    check_instance(
        "4x11_m3122111",
        exp_2type(
            2, 2, [2, 2, 1, 1, 3, 1, 1],
            [3342877, 487722, 3342021, 1, 4761032, 1, 2982172],
            [487722, 3342877, 1, 3342021, 4761032, 1, 2982172],
        ),
        expected_alpha=Fraction(2624377, 2380516),
    )
    check_instance(
        "4x12_m31221111",
        exp_2type(
            2, 2, [2, 2, 1, 1, 1, 1, 3, 1],
            [384486, 2633715, 1, 1, 2632820, 1, 3752224, 2351808],
            [2633715, 384486, 1, 1, 1, 2632820, 3752224, 2351808],
        ),
        expected_alpha=Fraction(2068355, 1876112),
    )

    # 3. New Cubic Family x^3 + 6x^2 - 6x - 2 = 0 (gamma_3 ≈ 1.1008304327): 6x14 & 5x12
    check_instance(
        "6x14_cubic_400",
        exp_2type(3, 3, [5, 1, 3, 3, 1, 1], [400, 242, 242, 40, 1, 242], [400, 242, 40, 242, 242, 1]),
        expected_alpha=Fraction(11, 10),
    )
    check_instance(
        "6x14_cubic_10000",
        exp_2type(3, 3, [5, 1, 3, 3, 1, 1], [10000, 6059, 6059, 1008, 1, 6059], [10000, 6059, 1008, 6059, 6059, 1]),
        expected_alpha=Fraction(688, 625),
    )
    check_instance(
        "6x14_cubic_1000000",
        exp_2type(
            3, 3, [5, 1, 3, 3, 1, 1],
            [1000000, 605913, 605913, 100830, 1, 605913],
            [1000000, 605913, 100830, 605913, 605913, 1],
        ),
        expected_alpha=Fraction(605913, 550415),
    )
    check_instance(
        "6x14_free_m513311",
        exp_2type(
            3, 3, [3, 3, 1, 1, 5, 1],
            [1027233, 6187573, 6186839, 1, 10206075, 6188287],
            [6187573, 1027233, 1, 6186839, 10206075, 6188287],
        ),
        expected_alpha=Fraction(3744436, 3402025),
    )
    check_instance(
        "5x12_cubic_500",
        exp_2type(3, 2, [4, 3, 3, 1, 1], [500, 50, 303, 1, 302], [9, 15, 1, 4100, 4]),
        expected_alpha=Fraction(11, 10),
    )
    check_instance(
        "5x12_43311_best",
        exp_2type(
            3, 2, [4, 3, 3, 1, 1],
            [4603345, 2789559, 464036, 2789313, 1],
            [863863, 101206, 1450900, 375897, 5045300],
        ),
        expected_alpha=Fraction(5067381, 4603345),
    )
    check_instance(
        "5x12_4122111_free",
        exp_2type(
            3, 2, [4, 1, 2, 2, 1, 1, 1],
            [5045454, 476196, 3181322, 476353, 2862690, 1, 7741481],
            [41953, 186770, 4035, 72121, 15775, 72171, 2989],
        ),
        expected_alpha=Fraction(920275, 840909),
    )

    # 4. Higher agent count (n=7, m=16)
    check_instance(
        "7x16_5+2_64321",
        exp_2type(
            5, 2, [6, 4, 3, 2, 1],
            [3475043, 217918, 1962665, 217824, 1961578],
            [33526, 67755, 5033, 262556, 14830],
        ),
        expected_alpha=Fraction(436027, 410329),
    )

    print("\n=== TARGET 3B: TIGHTEST 3-AGENT IDO INSTANCES (VERIFY <= 1-EFX) ===")
    target3b_cases = [
        ("3x9_min2_IDO", [[1000000]*3 + [543049]*2 + [811]*4] * 3),
        ("3x10_min1_IDO", [[1000000]*3 + [255011]*3 + [156]*4] * 3),
        ("3x11_min3_IDO", [
            [1000000]*5 + [332024]*2 + [311996, 266, 266, 266],
            [1000000]*5 + [332024]*2 + [346, 266, 266, 266],
            [1000000]*5 + [332024]*3 + [313, 266, 266],
        ]),
        ("3x12_min1_IDO", [[1000000]*5 + [183209]*3 + [455]*4] * 3),
    ]
    for name, C in target3b_cases:
        opt, _ = check_instance(name, C)
        assert opt <= Fraction(1, 1), f"UNEXPECTED COUNTEREXAMPLE {name}: {opt}"
    print("\nALL TARGET 3A AND TARGET 3B EXACT FRACTION ASSERTIONS PASSED!")
