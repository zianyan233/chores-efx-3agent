"""Baseline algorithms and verification metrics for additive chore EFX probing.

Implements:
- Exact EFX approximation ratio and diagnostics (pEF1, MPB, EFX-friendly check).
- Qin et al. (arXiv:2611.07468): MFCP, SSR, Packet Decomposition, APR, BRBI.
- Garg & Murhekar (arXiv:2507.19461): Chore-swap procedure from (weakly) lambda-EFX-friendly.
"""

from __future__ import annotations

import math
import sys
from collections import deque
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

CostMatrix = List[List[float]]
Allocation = List[List[int]]


def efx_ratio(costs: CostMatrix, alloc: Allocation) -> float:
    r"""Compute exact min alpha >= 1 such that alloc is alpha-EFX under costs.

    Recall: alloc is alpha-EFX iff for all i, j in N and all g in alloc[i],
        c_i(alloc[i] \ {g}) <= alpha * c_i(alloc[j]).
    Equivalently, with c_i^{-1}(X_i) = max_{g in X_i} c_i(X_i \ {g}) = sum(X_i) - min(X_i):
    If |X_i| <= 1, LHS = 0 -> ratio contribution is 1.0.
    If LHS > 0 and RHS == 0, returns float('inf').
    """
    n = len(costs)
    worst = 1.0
    for i in range(n):
        bundle_i = alloc[i]
        if len(bundle_i) <= 1:
            continue
        vals = [costs[i][g] for g in bundle_i]
        lhs = sum(vals) - min(vals)
        if lhs <= 0.0:
            continue
        for j in range(n):
            if i == j:
                continue
            rhs = sum(costs[i][g] for g in alloc[j])
            if rhs <= 0.0:
                return float("inf")
            r = lhs / rhs
            if r > worst:
                worst = r
    return worst


def efx_ratio_exact(costs_frac: List[List[Fraction]], alloc: Allocation) -> Fraction:
    """Exact Fraction EFX ratio for rational cost matrices."""
    n = len(costs_frac)
    worst = Fraction(1, 1)
    for i in range(n):
        bundle_i = alloc[i]
        if len(bundle_i) <= 1:
            continue
        vals = [costs_frac[i][g] for g in bundle_i]
        lhs = sum(vals) - min(vals)
        if lhs <= 0:
            continue
        for j in range(n):
            if i == j:
                continue
            rhs = sum(costs_frac[i][g] for g in alloc[j])
            if rhs <= 0:
                raise ZeroDivisionError(f"Agent {i} has positive residual {lhs} vs 0 bundle of {j}")
            r = lhs / rhs
            if r > worst:
                worst = r
    return worst


def verify_partition(alloc: Allocation, n: int, m: int) -> None:
    """Assert alloc is a valid complete partition of {0, ..., m-1} among n agents."""
    if len(alloc) != n:
        raise ValueError(f"Expected {n} bundles, got {len(alloc)}")
    seen: List[int] = []
    for b in alloc:
        seen.extend(b)
    if len(seen) != m or set(seen) != set(range(m)):
        raise ValueError(f"Invalid complete partition: m={m}, seen={sorted(seen)}")


def bundle_cost(costs_row: Sequence[float], bundle: Iterable[int]) -> float:
    return sum(costs_row[g] for g in bundle)


def pef1_ratio(prices: Sequence[float], alloc: Allocation) -> float:
    r"""Compute alpha >= 1 such that for all i, j: p(X_i \ {max_g}) <= alpha * p(X_j)."""
    n = len(alloc)
    worst = 1.0
    for i in range(n):
        b = alloc[i]
        if len(b) <= 1:
            continue
        ps = [prices[g] for g in b]
        lhs = sum(ps) - max(ps)
        if lhs <= 0.0:
            continue
        for j in range(n):
            if i == j:
                continue
            rhs = sum(prices[g] for g in alloc[j])
            if rhs <= 0.0:
                return float("inf")
            worst = max(worst, lhs / rhs)
    return worst


def mpb_ratio(costs: CostMatrix, prices: Sequence[float], alloc: Allocation) -> float:
    """Compute max_i max_{g in X_i} (c_i(g)/p_g) / min_{h in M} (c_i(h)/p_h)."""
    n = len(costs)
    m = len(prices)
    worst = 1.0
    for i in range(n):
        if not alloc[i]:
            continue
        gamma_i = min(costs[i][h] / prices[h] for h in range(m))
        if gamma_i <= 0.0:
            if any(costs[i][g] > 0 for g in alloc[i]):
                return float("inf")
            continue
        for g in alloc[i]:
            worst = max(worst, (costs[i][g] / prices[g]) / gamma_i)
    return worst


class Dinic:
    """Fast Dinic max-flow with floating-point capacities."""

    def __init__(self, num_nodes: int) -> None:
        self.n = num_nodes
        self.adj: List[List[List[object]]] = [[] for _ in range(num_nodes)]

    def add_edge(self, u: int, v: int, cap: float) -> None:
        fwd = [v, cap, len(self.adj[v])]
        rev = [u, 0.0, len(self.adj[u])]
        self.adj[u].append(fwd)
        self.adj[v].append(rev)

    def _bfs(self, s: int, t: int, level: List[int]) -> bool:
        for i in range(self.n):
            level[i] = -1
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for edge in self.adj[u]:
                v = int(edge[0])
                cap = float(edge[1])
                if cap > 1e-12 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        return level[t] >= 0

    def _dfs(self, u: int, t: int, pushed: float, level: List[int], it: List[int]) -> float:
        if pushed <= 1e-13 or u == t:
            return pushed
        adj_u = self.adj[u]
        while it[u] < len(adj_u):
            edge = adj_u[it[u]]
            v = int(edge[0])
            cap = float(edge[1])
            if cap > 1e-12 and level[v] == level[u] + 1:
                tr = self._dfs(v, t, min(pushed, cap), level, it)
                if tr > 1e-13:
                    edge[1] = cap - tr
                    rev = self.adj[v][int(edge[2])]
                    rev[1] = float(rev[1]) + tr
                    return tr
            it[u] += 1
        return 0.0

    def max_flow(self, s: int, t: int) -> float:
        flow = 0.0
        level = [-1] * self.n
        while self._bfs(s, t, level):
            it = [0] * self.n
            while True:
                pushed = self._dfs(s, t, 1e18, level, it)
                if pushed <= 1e-13:
                    break
                flow += pushed
        return flow

    def reachable_from(self, s: int, eps: float = 1e-10) -> List[bool]:
        vis = [False] * self.n
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for edge in self.adj[u]:
                v = int(edge[0])
                cap = float(edge[1])
                if cap > eps and not vis[v]:
                    vis[v] = True
                    q.append(v)
        return vis


def hopcroft_karp(num_left: int, num_right: int, edges: List[List[int]]) -> List[int]:
    """Maximum bipartite matching returning pair_u[u] in [0..num_right-1] or -1."""
    if sys.getrecursionlimit() < num_left + num_right + 1000:
        sys.setrecursionlimit(num_left + num_right + 1000)
    pair_u = [-1] * num_left
    pair_v = [-1] * num_right
    dist = [0] * num_left
    INF = 10**9

    # Greedy prematch (matches degree-1 chores immediately in O(E))
    for u in range(num_left):
        for v in edges[u]:
            if pair_v[v] == -1:
                pair_u[u] = v
                pair_v[v] = u
                break

    def bfs() -> bool:
        q = deque()
        for u in range(num_left):
            if pair_u[u] == -1:
                dist[u] = 0
                q.append(u)
            else:
                dist[u] = INF
        found = False
        while q:
            u = q.popleft()
            for v in edges[u]:
                u2 = pair_v[v]
                if u2 == -1:
                    found = True
                elif dist[u2] == INF:
                    dist[u2] = dist[u] + 1
                    q.append(u2)
        return found

    def dfs(u: int) -> bool:
        for v in edges[u]:
            u2 = pair_v[v]
            if u2 == -1 or (dist[u2] == dist[u] + 1 and dfs(u2)):
                pair_u[u] = v
                pair_v[v] = u
                return True
        dist[u] = INF
        return False

    while bfs():
        for u in range(num_left):
            if pair_u[u] == -1:
                dfs(u)
    return pair_u


def prepare_positive_costs(costs: CostMatrix, eps: float) -> Tuple[CostMatrix, bool]:
    """Replicate Alg 1 lines 4-9: perturb costs if any entry is zero."""
    n = len(costs)
    m = len(costs[0])
    min_c = min(costs[i][g] for i in range(n) for g in range(m))
    if min_c > 0.0:
        return [row[:] for row in costs], False
    xi = eps / (32.0 * m)
    out: CostMatrix = []
    for i in range(n):
        pos = [x for x in costs[i] if x > 0.0]
        if not pos:
            out.append([xi] * m)
        else:
            min_pos = min(pos)
            # Scale so every nonzero cost >= 1.0 (mimics LCM integer scaling cleanly for floats)
            scale = 1.0 / min_pos
            out.append([costs[i][g] * scale + xi for g in range(m)])
    return out, True


def compute_water_level(r: List[float], n: int, beta: float) -> Tuple[float, List[float], List[float]]:
    """Solve sum_g min(s * r_g, beta) = n cleanly via sorted prefix."""
    m = len(r)
    if m * beta <= n + 1e-12:
        raise ValueError(f"Need m*beta > n, got m={m}, beta={beta}, n={n}")
    order = sorted(range(m), key=lambda g: r[g], reverse=True)
    total_r = sum(r)
    rem_r = total_r
    s = n / total_r
    # Try h = 0, 1, ..., m-1 capped chores (the h largest r_g's)
    for h in range(m):
        if h > 0:
            rem_r -= r[order[h - 1]]
        if rem_r <= 0.0:
            continue
        cand_s = (n - h * beta) / rem_r
        if cand_s <= 0.0:
            continue
        ok = True
        if h > 0 and cand_s * r[order[h - 1]] < beta - 1e-11:
            ok = False
        if cand_s * r[order[h]] > beta + 1e-11:
            ok = False
        if ok:
            s = cand_s
            break
    p = [s * r[g] for g in range(m)]
    q = [min(pg, beta) for pg in p]
    return s, p, q


def mfcp(
    c_hat: CostMatrix,
    t: float,
    beta: float,
    sink_slack_factor: Optional[float] = None,
    max_iters: int = 10000,
) -> Dict[str, object]:
    """Max-Flow Capped Price (Alg 2 of arXiv:2611.07468)."""
    n = len(c_hat)
    m = len(c_hat[0])
    v = [1.0] * n
    sink_cap = 1.0 + (t / n if sink_slack_factor is None else sink_slack_factor)

    s_node = 0
    chore_off = 1
    agent_off = 1 + m
    t_node = 1 + m + n

    for it in range(max_iters):
        r = [min(v[i] * c_hat[i][g] for i in range(n)) for g in range(m)]
        s, p, q = compute_water_level(r, n, beta)

        dinic = Dinic(t_node + 1)
        chore_agent_edge_idx: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        for g in range(m):
            dinic.add_edge(s_node, chore_off + g, q[g])
            thresh = (1.0 + t) * r[g] + 1e-15 * r[g]
            for i in range(n):
                if v[i] * c_hat[i][g] <= thresh:
                    idx_in_adj = len(dinic.adj[chore_off + g])
                    dinic.add_edge(chore_off + g, agent_off + i, float(n))
                    chore_agent_edge_idx[g].append((i, idx_in_adj))
        for i in range(n):
            dinic.add_edge(agent_off + i, t_node, sink_cap)

        F = dinic.max_flow(s_node, t_node)
        if F >= n - 1e-8:
            # Extract fractional shares w[i][g] = f_{ig} / q_g
            w = [[0.0] * m for _ in range(n)]
            for g in range(m):
                qg = q[g]
                if qg <= 0.0:
                    # Should not happen since c_hat > 0
                    elig_i = chore_agent_edge_idx[g][0][0]
                    w[elig_i][g] = 1.0
                    continue
                row_sum = 0.0
                for i, idx_in_adj in chore_agent_edge_idx[g]:
                    rem_cap = float(dinic.adj[chore_off + g][idx_in_adj][1])
                    sent = float(n) - rem_cap
                    if sent > 1e-12:
                        w[i][g] = sent / qg
                        row_sum += w[i][g]
                if row_sum > 0.0 and abs(row_sum - 1.0) > 1e-9:
                    for i in range(n):
                        w[i][g] /= row_sum
                elif row_sum == 0.0:
                    elig_i = chore_agent_edge_idx[g][0][0]
                    w[elig_i][g] = 1.0

            gamma = [min(c_hat[i][g] / p[g] for g in range(m)) for i in range(n)]
            incomes = [sum(q[g] * w[i][g] for g in range(m)) for i in range(n)]
            return {
                "p": p,
                "q": q,
                "gamma": gamma,
                "w": w,
                "v": v,
                "s": s,
                "incomes": incomes,
                "iters": it + 1,
            }

        vis = dinic.reachable_from(s_node, eps=1e-9)
        S_agents = [i for i in range(n) if vis[agent_off + i]]
        if not S_agents:
            raise RuntimeError(f"MFCP stalled at iter {it}: F={F} < n={n}, empty reachable agents")

        S_set = set(S_agents)
        non_S = [j for j in range(n) if j not in S_set]
        C_chores = [g for g in range(m) if vis[chore_off + g]]
        non_C = [g for g in range(m) if not vis[chore_off + g]]

        # Exact multi-step jump when all g in M\C already have their minimizer in N\S
        step_k = 1
        if non_S and C_chores:
            non_C_pinned = all(
                min(v[j] * c_hat[j][g] for j in non_S) <= r[g] * (1.0 + 1e-11)
                for g in non_C
            )
            if non_C_pinned:
                min_gap = float("inf")
                for g in C_chores:
                    min_non_s = min(v[j] * c_hat[j][g] for j in non_S)
                    ratio_g = min_non_s / ((1.0 + t) * r[g])
                    if ratio_g < min_gap:
                        min_gap = ratio_g
                if min_gap > (1.0 + t) ** 2:
                    step_k = max(1, int(math.floor(math.log(min_gap) / math.log(1.0 + t))) - 1)
                    step_k = min(step_k, 50000)

        factor = (1.0 + t) ** step_k
        for i in S_agents:
            v[i] *= factor
        min_v = min(v)
        if min_v > 1e6 or min_v < 1e-6:
            v = [vi / min_v for vi in v]

    raise RuntimeError(f"MFCP exceeded max_iters={max_iters}")


def ssr(
    p: List[float],
    q: List[float],
    w: List[List[float]],
    beta: float,
) -> Allocation:
    """Sorted-Slot Rounding (Alg 3 of arXiv:2611.07468)."""
    n = len(w)
    m = len(p)

    # Sort chores globally in nonincreasing order of q_g, ties broken by p_g (so p_g > beta first)
    chore_order = sorted(range(m), key=lambda g: (-q[g], -p[g], g))

    slot_owner: List[int] = []
    # Map (g) -> list of slot indices with positive share
    chore_slot_edges: List[List[int]] = [[] for _ in range(m)]

    for i in range(n):
        mass = sum(w[i][g] for g in range(m))
        ell_i = max(1, math.ceil(mass - 1e-10))
        agent_slots = list(range(len(slot_owner), len(slot_owner) + ell_i))
        slot_owner.extend([i] * ell_i)

        cur_slot_idx = 0
        rem_cap = 1.0
        for g in chore_order:
            rem_share = w[i][g]
            if rem_share <= 1e-12:
                continue
            while rem_share > 1e-12 and cur_slot_idx < ell_i:
                take = min(rem_share, rem_cap)
                if take > 1e-12:
                    chore_slot_edges[g].append(agent_slots[cur_slot_idx])
                rem_share -= take
                rem_cap -= take
                if rem_cap <= 1e-11:
                    cur_slot_idx += 1
                    rem_cap = 1.0

    num_slots = len(slot_owner)
    pair_u = hopcroft_karp(m, num_slots, chore_slot_edges)
    alloc: Allocation = [[] for _ in range(n)]
    for g in range(m):
        sl = pair_u[g]
        if sl < 0:
            raise RuntimeError(f"SSR failed to match chore {g} (num_slots={num_slots})")
        alloc[slot_owner[sl]].append(g)
    verify_partition(alloc, n, m)
    return alloc


def decompose_packets_k1(
    Y: Allocation, p: List[float], beta: float
) -> Tuple[Allocation, List[List[List[int]]]]:
    """Split each Y_i into S_i and up to 2 single-chore packets (for k=1)."""
    n = len(Y)
    S: Allocation = []
    K: List[List[List[int]]] = []
    for i in range(n):
        high = sorted([g for g in Y[i] if p[g] > beta], key=lambda g: -p[g])
        if len(high) > 2:
            raise RuntimeError(f"SSR invariant violated: agent {i} has {len(high)} > 2 high-price chores")
        pkts = [[g] for g in high]
        high_set = set(high)
        S_i = [g for g in Y[i] if g not in high_set]
        S.append(S_i)
        K.append(pkts)
    return S, K


def apr(
    c_hat: CostMatrix,
    S: Allocation,
    K: List[List[List[int]]],
    lam: float,
    k: int = 1,
) -> Allocation:
    """Adaptive Packet Reallocation (Alg 4 of arXiv:2611.07468)."""
    n = len(c_hat)
    # Pool of all packets
    available: List[Tuple[int, List[int]]] = []
    pid = 0
    for i in range(n):
        for pkt in K[i]:
            available.append((pid, pkt))
            pid += 1

    active = [i for i in range(n) if len(K[i]) > 0]
    chosen: List[List[List[int]]] = [[] for _ in range(n)]

    # Pass 1: active agents choose cheapest packets in fixed order
    remaining = list(available)
    for i in active:
        nu = len(K[i])
        remaining.sort(key=lambda item: (sum(c_hat[i][g] for g in item[1]), item[0]))
        for _ in range(nu):
            _, pkt = remaining.pop(0)
            chosen[i].append(pkt)

    X: Allocation = [S[i][:] + [g for pkt in chosen[i] for g in pkt] for i in range(n)]

    def residual_k(agent: int, bundle: List[int]) -> float:
        if len(bundle) <= k:
            return 0.0
        vals = sorted(c_hat[agent][g] for g in bundle)
        return sum(vals[k:])

    # Pass 2: repair in the same fixed order
    for i in active:
        nu = len(chosen[i])
        others = [j for j in range(n) if j != i]
        others.sort(key=lambda j: (bundle_cost(c_hat[i], X[j]), j))
        j1 = others[0]
        B1 = X[j1]
        b1 = bundle_cost(c_hat[i], B1)
        if residual_k(i, X[i]) <= lam * b1 + 1e-12:
            continue
        if nu == 1:
            pkt = chosen[i][0]
            X[i] = S[i][:] + B1[:]
            X[j1] = pkt[:]
        else:
            p0, p1 = chosen[i][0], chosen[i][1]
            c0, c1 = bundle_cost(c_hat[i], p0), bundle_cost(c_hat[i], p1)
            Q_plus, Q_minus = (p0, p1) if c0 >= c1 else (p1, p0)
            if len(others) >= 2:
                j2 = others[1]
                B2 = X[j2]
                b2 = bundle_cost(c_hat[i], B2)
            else:
                j2 = -1
                B2 = []
                b2 = float("inf")
            if bundle_cost(c_hat[i], Q_minus) <= b2:
                X[i] = S[i][:] + Q_minus[:] + B1[:]
                X[j1] = Q_plus[:]
            else:
                X[i] = S[i][:] + B1[:] + B2[:]
                X[j1] = Q_plus[:]
                X[j2] = Q_minus[:]

    return X


def brbi(costs: CostMatrix, k: int = 1) -> Allocation:
    """Balanced Reservation and Block Insertion (Alg 5 of arXiv:2611.07468)."""
    n = len(costs)
    m = len(costs[0])
    if m <= k * n:
        alloc: Allocation = [[] for _ in range(n)]
        for idx, g in enumerate(range(m)):
            alloc[idx % n].append(g)
        return alloc

    extra = m - k * n
    r = [extra // n + (1 if i < (extra % n) else 0) for i in range(n)]
    R = set(range(m))
    E: List[List[int]] = [[] for _ in range(n)]
    for i in range(n - 1, -1, -1):
        picked = sorted(R, key=lambda g: (costs[i][g], g))[: r[i]]
        E[i] = picked
        R.difference_update(picked)

    R_list = sorted(R)
    X: Allocation = [R_list[i * k : (i + 1) * k] for i in range(n)]

    for i in range(n):
        j = min(range(n), key=lambda h: (bundle_cost(costs[i], X[h]), h))
        if j == i:
            X[i] = X[i] + E[i]
        else:
            X[i], X[j] = X[j] + E[i], X[i]
    return X


def qin_baseline(costs: CostMatrix, eps: float = 0.01) -> Tuple[Allocation, Dict[str, object]]:
    """Full Qin et al. (arXiv:2611.07468) algorithm for EFX (k=1)."""
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1"}
    if m <= 2 * n:
        return brbi(costs, k=1), {"branch": "BRBI"}

    c_hat, perturbed = prepare_positive_costs(costs, eps)
    t = min(0.01, eps / 100.0)
    beta = 0.5 + t
    lam0 = 3.0 + eps / 4.0

    cert = mfcp(c_hat, t=t, beta=beta)
    Y = ssr(cert["p"], cert["q"], cert["w"], beta=beta)  # type: ignore[arg-type]
    S, K = decompose_packets_k1(Y, cert["p"], beta=beta)  # type: ignore[arg-type]
    X = apr(c_hat, S, K, lam=lam0, k=1)
    verify_partition(X, n, m)
    return X, {"branch": "MFCP+SSR+APR", "perturbed": perturbed, **cert}


def gm_swap(
    costs: CostMatrix,
    init_alloc: Allocation,
    N_0: Sequence[int],
    N_H: Sequence[int],
    lam: float,
) -> Allocation:
    """Garg & Murhekar (arXiv:2507.19461) Alg 1 chore-swap procedure."""
    n = len(costs)
    X = [b[:] for b in init_alloc]
    S: Dict[int, List[int]] = {}
    H: List[int] = []
    for i in N_H:
        if not X[i]:
            raise ValueError(f"N_H agent {i} must have nonempty bundle")
        j_i = max(X[i], key=lambda g: (costs[i][g], g))
        H.append(j_i)
        S[i] = [g for g in X[i] if g != j_i]

    # Phase 1: Re-allocate H in fixed round-robin order over N_H
    H_rem = list(H)
    j_assigned: Dict[int, int] = {}
    for i in N_H:
        j_i = min(H_rem, key=lambda g: (costs[i][g], g))
        H_rem.remove(j_i)
        j_assigned[i] = j_i
        X[i] = S[i][:] + [j_i]

    # Phase 2: Chore swaps in the same order
    for i in N_H:
        if len(X[i]) <= 1:
            continue
        vals = [costs[i][g] for g in X[i]]
        lhs = sum(vals) - min(vals)
        ell = min((h for h in range(n) if h != i), key=lambda h: (bundle_cost(costs[i], X[h]), h))
        min_cost = bundle_cost(costs[i], X[ell])
        if lhs > lam * min_cost + 1e-11:
            # Swap with j_assigned[i] (or argmax if S[i] had something; alg uses j_i)
            ji = j_assigned[i]
            X[i] = [g for g in X[i] if g != ji] + X[ell]
            X[ell] = [ji]
    return X
