"""Non-MFCP Algorithm Design & Ruthless Verification Suite (Track 2).

Compares four non-MFCP / post-MFCP paradigms against Qin_baseline and all Track A
& Track 2 adversarial counterexamples:
1. 2A_w_bkv_gm(alpha=1.25 / 1.40): Dynamic weight-scaled 1-MPB alternating pull + GM swap.
2. 2B_split_flow: Multi-recipient bundle splitting + protected-singleton re-flow.
3. 2B_two_pass_mfcp: Heavy-chore reservation + second non-uniform capacity MFCP pass.
4. 2C_comb_norm: Pure combinatorial normalized greedy + monotone EFX local swaps.
"""

from __future__ import annotations

import json
import random
import sys
import time
from collections import deque
from typing import Callable, Dict, List, Tuple

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))

from adversary import (
    asymmetric_trap_instances,
    evolve_worst_case,
    generate_random_suite,
    qin_table1_instance,
)
from baseline import (
    Allocation,
    CostMatrix,
    Dinic,
    apr,
    brbi,
    bundle_cost,
    compute_water_level,
    decompose_packets_k1,
    efx_ratio,
    gm_swap,
    mfcp,
    mpb_ratio,
    pef1_ratio,
    prepare_positive_costs,
    qin_baseline,
    ssr,
    verify_partition,
)
from verify_track_a import (
    make_cascade_instance,
    make_domino_5group,
    make_period2_cycle_instance,
    make_route_a2_tight_gk,
    make_tight_4gk,
)


def _p_hat(p: List[float], bundle: List[int]) -> float:
    if len(bundle) <= 1:
        return 0.0
    ps = [p[g] for g in bundle]
    return sum(ps) - max(ps)


def _pef1_gm_bridge_norm(costs_nd: CostMatrix, X: Allocation, p: List[float]) -> Allocation:
    """Normalize prices so min(p(X_i)) == 1.0 before invoking GM swap (avoids 1e-11 additive drift)."""
    n = len(costs_nd)
    m = len(costs_nd[0])
    if any(len(b) == 0 for b in X):
        return X
    bp = [sum(p[g] for g in b) for b in X]
    rho = min(bp)
    if rho <= 0.0:
        return X
    p_norm = [pg / rho for pg in p]
    gamma = [min(costs_nd[i][g] / p_norm[g] for g in range(m)) for i in range(n)]
    d_scaled = [[costs_nd[i][g] / gamma[i] for g in range(m)] for i in range(n)]

    N_0 = [i for i in range(n) if p_norm[max(X[i], key=lambda g: p_norm[g])] <= 1.0 + 1e-12]
    N_H = [i for i in range(n) if i not in N_0]
    if not N_H:
        return X
    alpha_p = pef1_ratio(p_norm, X)
    mpb_a = mpb_ratio(costs_nd, p_norm, X)
    lam = mpb_a * (1.0 + alpha_p) + 1e-7
    return gm_swap(d_scaled, X, N_0, N_H, lam=lam)


# ---------------------------------------------------------------------------
# Paradigm 2A: Dynamic Weight-Scaled 1-MPB Alternating Pull + GM Swap
# ---------------------------------------------------------------------------
def algo_2A_w_bkv_gm(
    costs: CostMatrix,
    alpha: float = 1.25,
    max_iters: int = 15000,
    eps_zero: float = 1e-5,
) -> Tuple[Allocation, Dict[str, object]]:
    """Escapes fixed-price MFCP completely via dynamic agent-weight scaling in LP(w)."""
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"iters": 0, "tr": 0, "wj": 0, "pef1": 1.0, "mpb": 1.0}
    if m <= 2 * n:
        X0 = brbi(costs, k=1)
        return X0, {"iters": 0, "tr": 0, "wj": 0, "pef1": 1.0, "mpb": 1.0}

    c_hat, _ = prepare_positive_costs(costs, eps_zero)
    phi = 0.6180339887498949
    e_const = 0.7182818284590452
    c_nd = [
        [c_hat[i][g] * (1.0 + 1e-7 * (((i * m + g + 1) * phi + (i + 1) * e_const) % 1.0)) for g in range(m)]
        for i in range(n)
    ]

    w = [1.0] * n
    p = [0.0] * m
    X: Allocation = [[] for _ in range(n)]
    owner_of = [-1] * m
    for g in range(m):
        bi = min(range(n), key=lambda i: w[i] * c_nd[i][g])
        p[g] = w[bi] * c_nd[bi][g]
        X[bi].append(g)
        owner_of[g] = bi

    def build_tight() -> List[List[int]]:
        adj: List[List[int]] = [[] for _ in range(n)]
        for g in range(m):
            pt = p[g] * (1.0 + 1e-13)
            for i in range(n):
                if w[i] * c_nd[i][g] <= pt:
                    adj[i].append(g)
        return adj

    tight_adj = build_tight()
    tr = 0
    wj = 0
    iters = 0

    for it in range(max_iters):
        iters = it + 1
        bp = [sum(p[g] for g in X[i]) for i in range(n)]
        rho = min(bp)
        tol_r = rho * 1e-12
        viol_set = {i for i in range(n) if len(X[i]) >= 2 and _p_hat(p, X[i]) > alpha * rho + tol_r}
        if not viol_set:
            break

        U = [i for i in range(n) if bp[i] <= rho * (1.0 + 1e-12)]
        U_set = set(U)
        q = deque(U)
        vis = set(U)
        parent: Dict[int, Tuple[int, int]] = {}
        found = None
        while q and found is None:
            u = q.popleft()
            for g in tight_adj[u]:
                owner = owner_of[g]
                if owner == u:
                    continue
                if owner in viol_set or (u in U_set and bp[owner] - p[g] > alpha * rho + tol_r):
                    found = (u, g, owner)
                    break
                if bp[owner] - p[g] <= alpha * rho + tol_r and owner not in vis:
                    vis.add(owner)
                    parent[owner] = (u, g)
                    q.append(owner)

        if found is not None:
            pu, gl, ko = found
            path = [(pu, gl, ko)]
            cur = pu
            while cur in parent:
                pa, gm = parent[cur]
                path.append((pa, gm, cur))
                cur = pa
            path.reverse()
            a = 0
            for r in range(1, len(path)):
                ir, gn, _ = path[r]
                gp = path[r - 1][1]
                if bp[ir] - p[gp] + p[gn] <= rho + tol_r:
                    a = r
            for r in range(a, len(path)):
                rec, gmv, snd = path[r]
                X[snd].remove(gmv)
                X[rec].append(gmv)
                owner_of[gmv] = rec
            tr += 1
        else:
            q_all = deque(U)
            R_all = set(U)
            while q_all:
                u = q_all.popleft()
                for g in tight_adj[u]:
                    owner = owner_of[g]
                    if owner not in R_all:
                        R_all.add(owner)
                        q_all.append(owner)
            non_R = [k for k in range(n) if k not in R_all]
            if not non_R:
                q2 = deque(U)
                vis2 = set(U)
                par2: Dict[int, Tuple[int, int]] = {}
                f2 = None
                while q2 and f2 is None:
                    u = q2.popleft()
                    for g in tight_adj[u]:
                        owner = owner_of[g]
                        if owner == u:
                            continue
                        if owner in viol_set or bp[owner] - p[g] > alpha * rho + tol_r:
                            f2 = (u, g, owner)
                            break
                        if owner not in vis2:
                            vis2.add(owner)
                            par2[owner] = (u, g)
                            q2.append(owner)
                if f2 is not None:
                    pu, gl, ko = f2
                    path = [(pu, gl, ko)]
                    cur = pu
                    while cur in par2:
                        pa, gm = par2[cur]
                        path.append((pa, gm, cur))
                        cur = pa
                    path.reverse()
                    a = 0
                    for r in range(1, len(path)):
                        ir, gn, _ = path[r]
                        gp = path[r - 1][1]
                        if bp[ir] - p[gp] + p[gn] <= rho + tol_r:
                            a = r
                    for r in range(a, len(path)):
                        rec, gmv, snd = path[r]
                        X[snd].remove(gmv)
                        X[rec].append(gmv)
                        owner_of[gmv] = rec
                    tr += 1
                    continue
                break

            best_b = 0.0
            for i in R_all:
                wi = w[i]
                ci = c_nd[i]
                for k in non_R:
                    for g in X[k]:
                        cb = p[g] / (wi * ci[g])
                        if cb < 1.0 - 1e-13 and cb > best_b:
                            best_b = cb
            if best_b <= 0.0 or best_b >= 1.0 - 1e-14:
                best_b = 0.999999
            for i in R_all:
                w[i] *= best_b
            mw = max(w)
            if mw < 1e-6 or mw > 1e6:
                w = [wi / mw for wi in w]
            for g in range(m):
                p[g] = min(w[i] * c_nd[i][g] for i in range(n))
            tight_adj = build_tight()
            wj += 1

    X_gm = _pef1_gm_bridge_norm(c_nd, X, p)
    r_pre = efx_ratio(costs, X)
    r_post = efx_ratio(costs, X_gm)
    X_out = X if r_pre <= r_post else X_gm
    verify_partition(X_out, n, m)
    return X_out, {
        "iters": iters,
        "tr": tr,
        "wj": wj,
        "pef1": pef1_ratio(p, X),
        "mpb": mpb_ratio(c_nd, p, X),
    }


# ---------------------------------------------------------------------------
# Paradigm 2B-1: Multi-Recipient Bundle Splitting + Protected-Singleton Re-Flow
# ---------------------------------------------------------------------------
def algo_2B_split_flow(
    costs: CostMatrix,
    lam: float = 2.4,
    t: float = 0.002,
    eps: float = 0.02,
) -> Tuple[Allocation, Dict[str, object]]:
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1"}
    if m <= 2 * n:
        return brbi(costs, k=1), {"branch": "BRBI"}

    c_hat, _ = prepare_positive_costs(costs, eps)
    beta = 0.5 + t
    cert = mfcp(c_hat, t=t, beta=beta)
    p: List[float] = cert["p"]  # type: ignore[assignment]
    Y = ssr(p, cert["q"], cert["w"], beta=beta)  # type: ignore[arg-type]
    S, K = decompose_packets_k1(Y, p, beta=beta)
    X = apr(c_hat, S, K, lam=lam, k=1)

    b_costs = [[bundle_cost(c_hat[i], X[j]) for j in range(n)] for i in range(n)]
    for _ in range(8 * n):
        worst_i = -1
        worst_r = lam + 1e-9
        worst_j = -1
        for i in range(n):
            if len(X[i]) <= 1:
                continue
            vals = [c_hat[i][g] for g in X[i]]
            lhs = sum(vals) - min(vals)
            j = min((h for h in range(n) if h != i), key=lambda h: b_costs[i][h])
            rhs = b_costs[i][j]
            r = float("inf") if rhs <= 0.0 else lhs / rhs
            if r > worst_r:
                worst_r, worst_i, worst_j = r, i, j
        if worst_i < 0:
            break

        old_X = [b[:] for b in X]
        cand_Qs = list(
            dict.fromkeys(
                [
                    max(old_X[worst_i], key=lambda g: c_hat[worst_i][g]),
                    max(old_X[worst_i], key=lambda g: p[g]),
                    min(old_X[worst_i], key=lambda g: c_hat[worst_j][g]),
                ]
            )
        )
        cur_r = efx_ratio(c_hat, old_X)
        best_r = cur_r - 1e-9
        best_state = None
        tgts = [worst_j] + sorted([k for k in range(n) if k not in (worst_i, worst_j)], key=lambda k: b_costs[worst_i][k])[:3]
        for qg in cand_Qs:
            for tj in tgts:
                pool = old_X[tj][:]
                X[worst_i] = [g for g in old_X[worst_i] if g != qg]
                X[tj] = [qg]
                pool.sort(key=lambda g: -min(c_hat[k][g] for k in range(n) if k != tj))
                for g in pool:
                    best_k = min(
                        (k for k in range(n) if k != tj),
                        key=lambda k: (
                            (bundle_cost(c_hat[k], X[k]) + c_hat[k][g])
                            / max(1e-12, min(bundle_cost(c_hat[k], X[h]) for h in range(n) if h != k)),
                            c_hat[k][g] / max(1e-12, p[g]),
                        ),
                    )
                    X[best_k].append(g)
                r1 = efx_ratio(c_hat, X)
                if r1 < best_r:
                    best_r, best_state = r1, [b[:] for b in X]

                X[worst_i] = [g for g in old_X[worst_i] if g != qg]
                X[tj] = old_X[tj][:] + [qg]
                for k in range(n):
                    if k not in (worst_i, tj):
                        X[k] = old_X[k][:]
                r2 = efx_ratio(c_hat, X)
                if r2 < best_r:
                    best_r, best_state = r2, [b[:] for b in X]

                for k in range(n):
                    X[k] = old_X[k][:]

        if best_state is not None:
            X = best_state
            b_costs = [[bundle_cost(c_hat[i], X[j]) for j in range(n)] for i in range(n)]
        else:
            break

    verify_partition(X, n, m)
    return X, {"branch": "2B_split_flow"}


# ---------------------------------------------------------------------------
# Paradigm 2B-2: Heavy-Bundle Reservation + Second Non-Uniform MFCP Pass
# ---------------------------------------------------------------------------
def algo_2B_two_pass_mfcp(
    costs: CostMatrix,
    t: float = 0.002,
    eps: float = 0.02,
) -> Tuple[Allocation, Dict[str, object]]:
    """Pass 1 MFCP+SSR identifies heavy bundles (p > 1.33); reserves heavy/singleton
    chores and re-flows low-price chores via a second non-uniform capacity MFCP."""
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1"}
    if m <= 2 * n:
        return brbi(costs, k=1), {"branch": "BRBI"}

    c_hat, _ = prepare_positive_costs(costs, eps)
    beta = 0.5 + t
    cert = mfcp(c_hat, t=t, beta=beta)
    p: List[float] = cert["p"]  # type: ignore[assignment]
    Y = ssr(p, cert["q"], cert["w"], beta=beta)  # type: ignore[arg-type]

    # Identify heavy chores (p > beta) + if any bundle > 1.33, reserve up to n heavy singletons
    S, K = decompose_packets_k1(Y, p, beta=beta)
    X1 = apr(c_hat, S, K, lam=2.4, k=1)

    # Reserve max-price chore from each agent with p(X1[i]) > 1.25 (or all p_g > beta)
    reserved_chores = [max(X1[i], key=lambda g: p[g]) for i in range(n) if sum(p[g] for g in X1[i]) > 1.25 and X1[i]]
    # Ensure reserved chores stay fixed as singletons on lightest/compatible agents via BRBI-matching or keep on current owner if singleton
    if not reserved_chores or len(reserved_chores) >= n:
        verify_partition(X1, n, m)
        return X1, {"branch": "2B2_pass1"}

    res_set = set(reserved_chores)
    # Assign reserved chores to distinct agents minimizing c_hat[i][g] greedily, leaving remaining agents for L
    fixed: Allocation = [[] for _ in range(n)]
    used_agents = set()
    for g in sorted(reserved_chores, key=lambda x: -p[x]):
        ag = min((i for i in range(n) if i not in used_agents), key=lambda i: c_hat[i][g] / max(1e-12, p[g]))
        fixed[ag].append(g)
        used_agents.add(ag)

    L = [g for g in range(m) if g not in res_set]
    rem_agents = [i for i in range(n) if i not in used_agents]
    if not L or not rem_agents:
        verify_partition(X1, n, m)
        return X1, {"branch": "2B2_fallback"}

    # Second MFCP pass on L among rem_agents (equal target among rem_agents so reserved singletons don't get small chores!)
    n_rem = len(rem_agents)
    m_L = len(L)
    if n_rem == 1:
        fixed[rem_agents[0]] = L[:]
        r1 = efx_ratio(c_hat, X1)
        r2 = efx_ratio(c_hat, fixed)
        X_out = fixed if r2 < r1 else X1
        verify_partition(X_out, n, m)
        return X_out, {"branch": "2B2_single_rem"}
    if m_L <= 2 * n_rem:
        c_L = [[c_hat[i][g] for g in L] for i in rem_agents]
        Y_L_idx = brbi(c_L, k=1)
        for idx_a, ag in enumerate(rem_agents):
            fixed[ag] = [L[idx_g] for idx_g in Y_L_idx[idx_a]]
        verify_partition(fixed, n, m)
        return fixed, {"branch": "2B2_brbi_L"}

    c_L = [[c_hat[i][g] for g in L] for i in rem_agents]
    beta_L = max(0.5 + t, (n_rem + 0.5) / m_L)
    cert2 = mfcp(c_L, t=t, beta=beta_L)
    Y2_idx = ssr(cert2["p"], cert2["q"], cert2["w"], beta=beta_L)  # type: ignore[arg-type]
    S2, K2 = decompose_packets_k1(Y2_idx, cert2["p"], beta=beta_L)  # type: ignore[arg-type]
    X2_idx = apr(c_L, S2, K2, lam=2.4, k=1)
    for idx_a, ag in enumerate(rem_agents):
        fixed[ag] = [L[idx_g] for idx_g in X2_idx[idx_a]]

    r1 = efx_ratio(c_hat, X1)
    r2 = efx_ratio(c_hat, fixed)
    X_out = fixed if r2 < r1 else X1
    verify_partition(X_out, n, m)
    return X_out, {"branch": "2B2_two_pass_mfcp"}


# ---------------------------------------------------------------------------
# Paradigm 2C: Pure Combinatorial Normalized Greedy + Monotone EFX Swaps
# ---------------------------------------------------------------------------
def algo_2C_comb_norm(costs: CostMatrix) -> Tuple[Allocation, Dict[str, object]]:
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1"}
    if m <= 2 * n:
        return brbi(costs, k=1), {"branch": "BRBI"}

    c_hat, _ = prepare_positive_costs(costs, 1e-4)
    row_sums = [max(1e-12, sum(c_hat[i])) for i in range(n)]
    c_norm = [[c_hat[i][g] / row_sums[i] for g in range(m)] for i in range(n)]

    order = sorted(range(m), key=lambda g: -min(c_norm[i][g] for i in range(n)))
    X: Allocation = [[] for _ in range(n)]
    loads = [0.0] * n
    for g in order:
        min_cg = min(c_norm[i][g] for i in range(n))
        best_i = min(range(n), key=lambda i: (loads[i] + c_norm[i][g]) * (c_norm[i][g] / max(1e-12, min_cg)) ** 0.5)
        X[best_i].append(g)
        loads[best_i] += c_norm[best_i][g]

    b_costs = [[bundle_cost(c_hat[i], X[j]) for j in range(n)] for i in range(n)]
    for _ in range(4 * n):
        worst_r = 1.0
        wi, wj = -1, -1
        for i in range(n):
            if len(X[i]) <= 1:
                continue
            vals = [c_hat[i][g] for g in X[i]]
            lhs = sum(vals) - min(vals)
            for j in range(n):
                if i == j:
                    continue
                rhs = b_costs[i][j]
                r = float("inf") if rhs <= 0.0 else lhs / rhs
                if r > worst_r:
                    worst_r, wi, wj = r, i, j
        if worst_r <= 2.0 or wi < 0:
            break

        old_X = [b[:] for b in X]
        best_r = worst_r - 1e-9
        best_state = None
        cands = X[wi] if len(X[wi]) <= 16 else sorted(X[wi], key=lambda g: c_hat[wi][g])[-8:] + sorted(X[wi], key=lambda g: c_hat[wj][g])[:8]
        cands = list(dict.fromkeys(cands))
        for g in cands:
            for k in range(n):
                if k == wi:
                    continue
                X[wi] = [x for x in old_X[wi] if x != g]
                X[k] = old_X[k][:] + [g]
                r1 = efx_ratio(c_hat, X)
                if r1 < best_r:
                    best_r, best_state = r1, [b[:] for b in X]
                if len(old_X[k]) >= 1:
                    X[wi] = [x for x in old_X[wi] if x != g] + old_X[k][:]
                    X[k] = [g]
                    r2 = efx_ratio(c_hat, X)
                    if r2 < best_r:
                        best_r, best_state = r2, [b[:] for b in X]
                X[wi] = old_X[wi][:]
                X[k] = old_X[k][:]
        if best_state is not None:
            X = best_state
            b_costs = [[bundle_cost(c_hat[i], X[j]) for j in range(n)] for i in range(n)]
        else:
            break

    verify_partition(X, n, m)
    return X, {"branch": "2C_comb_norm"}


# ---------------------------------------------------------------------------
# Extra Adversarial Gadgets
# ---------------------------------------------------------------------------
def make_domino_9group_hard(r_A: int = 30, r_B: int = 20, D: int = 20) -> CostMatrix:
    zs = [0.499, 0.496, 0.49, 0.47, 0.42, 0.35, 0.25, 0.14]
    n = r_A + len(zs) * r_B
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    L = 1.0 - (r_A - 1) * 0.502 / r_A
    for a in range(r_A):
        for _ in range(D):
            ov = {a2: 1.02 * (L / D) for a2 in range(r_A) if a2 != a}
            for b in range(r_A, n):
                ov[b] = 1.02 * (L / D)
            chores.append((L / D, {a}, ov))
    for _ in range(r_A - 1):
        chores.append((0.503, set(range(r_A)), {}))
    for k, zk in enumerate(zs):
        base = r_A + k * r_B
        Pk = 1.0 - zk / r_B
        for j in range(r_B):
            ag = base + j
            for _ in range(D):
                chores.append((Pk / D, {ag}, {}))
        ov = {}
        for k2 in range(k + 1, len(zs)):
            base2 = r_A + k2 * r_B
            for j2 in range(r_B):
                ov[base2 + j2] = 1.02 * zk
        chores.append((zk, set(range(base, base + r_B)), ov))
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1e5 * pg)
    return c


def make_gk_da1_db30(r: int = 20, D_B: int = 30, eta: float = 0.002, delta0: float = 0.005) -> CostMatrix:
    rho = 0.5 - eta
    L = 1.0 - (r - 1) * 0.5 / r
    P = 1.0 - rho / r
    n = 2 * r
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    for a in range(r):
        chores.append((L, {a}, {b: (1.0 + delta0) * L for b in range(r, 2 * r)}))
    for _ in range(r - 1):
        chores.append((0.5, set(range(r)), {}))
    for b in range(r, 2 * r):
        for _ in range(D_B):
            chores.append((P / D_B, {b}, {}))
    chores.append((rho, set(range(r, 2 * r)), {}))
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1e5 * pg)
    return c


def make_2c_poisoned_rowsum(n: int = 4, m: int = 60) -> CostMatrix:
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    c[0][0] = 1e6
    for i in range(1, n):
        c[i][0] = 1.0
    for g in range(1, m):
        c[0][g] = 1.0
        for i in range(1, n):
            c[i][g] = 1.01
    return c


def make_c_trap() -> CostMatrix:
    return [
        [0.9, 1e8, 2.0, 1e8, 1e8, 1e8, 1e8],
        [1e8, 100.0, 1.0, 10.1, 10.1, 1e8, 1e8],
        [1e8, 1e8, 1e8, 10.0, 10.0, 10.0, 10.0],
    ]


def make_stress_suite(seed: int = 202612) -> List[Tuple[str, CostMatrix]]:
    rng = random.Random(seed)
    cases: List[Tuple[str, CostMatrix]] = []
    # 350 random cases from generate_random_suite (70 exact-zero fam4 cases!)
    cases.extend(generate_random_suite(seed=20261208, count=350))
    # Plus 200 extreme-scale / near-tie / clustered / bivalued stress cases
    for trial in range(200):
        n = rng.randint(3, 12)
        m = rng.randint(2 * n + 1, 3 * n + 10)
        mode = trial % 4
        if mode == 0:
            c = [[10.0 ** rng.uniform(-8, 8) for _ in range(m)] for _ in range(n)]
        elif mode == 1:
            base = [10.0 ** rng.uniform(0, 3) for _ in range(m)]
            c = [[base[g] * (1.0 + rng.uniform(0, 1e-3)) for g in range(m)] for _ in range(n)]
        elif mode == 2:
            c = [[0.0] * m for _ in range(n)]
            kg = rng.randint(2, max(2, n // 2))
            grp = [i % kg for i in range(n)]
            for g in range(m):
                tg = rng.randrange(kg)
                pg = 10.0 ** rng.uniform(-2, 2)
                for i in range(n):
                    c[i][g] = pg * rng.uniform(0.99, 1.01) if grp[i] == tg else pg * (10.0 ** rng.uniform(0.5, 5.0))
        else:
            k_bv = rng.choice([2.0, 5.0, 100.0, 1e4])
            c = [[rng.choice([1.0, k_bv]) for _ in range(m)] for _ in range(n)]
        cases.append((f"stress_{mode}_{trial}_n{n}_m{m}", c))
    return cases


def main() -> None:
    t_all = time.time()
    explicit_cases: List[Tuple[str, CostMatrix]] = [
        ("CE1_period2_cycle", make_period2_cycle_instance(4, 11)),
        ("CE2_cascade_D25", make_cascade_instance(25)),
        ("CE3_cascade_D40", make_cascade_instance(40)),
        ("CE4_tight_GK_r40", make_route_a2_tight_gk(r=40, D=30, eta=0.002, delta0=0.005)),
        ("CE4b_4gk_tight_r40", make_tight_4gk(r=40, D=30, Q_price=0.499, delta0=0.004)),
        ("CE5_domino_5group", make_domino_5group(r_A=20, r_B=20, D=20)),
        ("Domino_9group_hard", make_domino_9group_hard(r_A=30, r_B=20, D=20)),
        ("GK_Da1_Db30", make_gk_da1_db30(r=20, D_B=30)),
        ("Trap_untraversable", make_c_trap()),
        ("Trap_2C_rowsum", make_2c_poisoned_rowsum(n=4, m=60)),
    ]
    for r_val in [2, 3, 5, 8, 12]:
        explicit_cases.append((f"Table1_r{r_val}", qin_table1_instance(r=r_val, t=0.003, D=20 * r_val)))
    explicit_cases.extend(asymmetric_trap_instances())

    random_suite = make_stress_suite()
    full_suite = explicit_cases + random_suite
    print(f"Total static adversarial instances: {len(full_suite)} (explicit={len(explicit_cases)}, rand+stress={len(random_suite)})", flush=True)

    algos: List[Tuple[str, Callable[[CostMatrix], Allocation]]] = [
        ("Qin_baseline", lambda c: qin_baseline(c, eps=0.02)[0]),
        ("2A_w_bkv(1.25)", lambda c: algo_2A_w_bkv_gm(c, alpha=1.25)[0]),
        ("2A_w_bkv(1.40)", lambda c: algo_2A_w_bkv_gm(c, alpha=1.40)[0]),
        ("2B_split_flow", lambda c: algo_2B_split_flow(c, lam=2.4)[0]),
        ("2B_2pass_mfcp", lambda c: algo_2B_two_pass_mfcp(c)[0]),
        ("2C_comb_norm", lambda c: algo_2C_comb_norm(c)[0]),
    ]

    results: Dict[str, Dict[str, object]] = {}
    for name, fn in algos:
        t0 = time.time()
        explicit_scores: Dict[str, float] = {}
        worst_static = 1.0
        worst_static_finite = 1.0
        worst_case = ""
        worst_case_finite = ""
        zero_worst = 1.0
        ge_25 = 0
        ge_30 = 0
        errors = 0

        for sname, c in full_suite:
            try:
                X = fn(c)
                verify_partition(X, len(c), len(c[0]))
                r = efx_ratio(c, X)
            except Exception as exc:
                errors += 1
                r = float("inf")
                if errors <= 3:
                    print(f"  [ERR] {name} on {sname}: {exc}", flush=True)
            if sname in {k for k, _ in explicit_cases[:10]} or sname == "Table1_r12":
                explicit_scores[sname] = round(r, 4) if r < 1e9 else float("inf")
            if r > worst_static:
                worst_static = r
                worst_case = sname
            if r < float("inf") and r > worst_static_finite:
                worst_static_finite = r
                worst_case_finite = sname
            if "fam4" in sname and r < float("inf") and r > zero_worst:
                zero_worst = r
            if r >= 2.5 - 1e-9:
                ge_25 += 1
            if r >= 3.0 - 1e-9:
                ge_30 += 1

        # 500 evolutionary steps (250 on n=4,m=12 + 250 on n=5,m=16)
        def evo_safe(c: CostMatrix) -> Allocation:
            try:
                return fn(c)
            except Exception:
                return [[g % len(c) == i for g in range(len(c[0]))] for i in range(len(c))]  # dummy won't compile unless list

        def evo_fn(c: CostMatrix) -> Allocation:
            try:
                return fn(c)
            except Exception:
                # Return empty-first invalid EFX=inf fallback ONLY if MFCP Dinic throws on extreme random matrix
                alloc = [[] for _ in range(len(c))]
                alloc[0] = list(range(len(c[0])))
                return alloc

        evo1_r, _ = evolve_worst_case(evo_fn, n=4, m=12, steps=250, seed=101)
        evo2_r, _ = evolve_worst_case(evo_fn, n=5, m=16, steps=250, seed=202)
        overall = max(worst_static, evo1_r, evo2_r)
        dt = time.time() - t0
        results[name] = {
            "static_worst": worst_static,
            "static_worst_case": worst_case,
            "static_worst_finite": worst_static_finite,
            "static_worst_finite_case": worst_case_finite,
            "zero_worst": zero_worst,
            "ge_2.5": ge_25,
            "ge_3.0": ge_30,
            "errors": errors,
            "evo_4_12_250": evo1_r,
            "evo_5_16_250": evo2_r,
            "overall": overall,
            "time_s": round(dt, 2),
            "explicit_scores": explicit_scores,
        }
        print(
            f"{name:15s} | st_fin={worst_static_finite:8.4f} ({worst_case_finite:18s}) | st_all={worst_static:8.4f} | "
            f"zero={zero_worst:6.4f} | err={errors:2d} >=2.5:{ge_25:3d} >=3.0:{ge_30:3d} | evo={max(evo1_r, evo2_r):7.4f} | overall={overall:8.4f} | {dt:5.1f}s",
            flush=True,
        )

    out = {
        "total_static": len(full_suite),
        "total_evo_steps_per_algo": 500,
        "elapsed_s": round(time.time() - t_all, 2),
        "results": results,
    }
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "non_mfcp_results.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved non_mfcp_results.json", flush=True)


if __name__ == "__main__":
    main()
