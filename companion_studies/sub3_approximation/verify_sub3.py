"""Track B Sub-3 EFX Breakthrough Architecture & Adversarial Verification Suite.

Evaluates and compares:
1. Qin_baseline (arXiv:2611.07468): MFCP + SSR + APR (BRBI for m <= 2n).
2. Murhekar_2611 (arXiv:2611.21387): ER-FPTAS(c=0.5) + Rounding + Flexible Threshold + GM_swap (BRBI m <= 2n).
3. Murhekar_BRBI3n: Same with Qin's BRBI(k=1) for m <= 3n (proved <= 2-EFX).
4. B1_AdaptCap_ER: Two-pass adaptive non-uniform caps c_j in Murhekar ER-FPTAS.
5. B2_WeakSplit_ER: Weakly-EFX-friendly threshold + cross-group private-chore splitting from ER.
6. 2A_w_bkv(1.25): Original Track 2 algo_2A_w_bkv_gm (fixed max_iters=15000).
7. B3_2A_certified(1.25): Repaired 2A (BRBI m<=3n, exact zero-safety, scaled max_iters + cycle guard).
8. B3_2A_ER_warm(1.25): ER-FPTAS warm-started certified 2A + GM bridge (solves Diag_B3a_M131072 fast!).

Benchmarks across:
- All 576 static adversarial instances from test_non_mfcp.py (CE1..CE5, Domino9, GK_Da1_Db30, Table1, Suite B, 350 rand+zero, 200 extreme stress).
- 6 new targeted Sub-3 adversarial gadgets (Diag_B3a_M131072, Diag_B3a_M2000, Diag_ExactER_GK_r40, CE_B1_escape61_r30, CE_B1_band40_r30, CE_BFS2_stress).
- 500 EFX-maximizing evolutionary steps (250 at (4,12) + 250 at (5,16)) + 250 iteration-maximizing evolutionary steps.
"""

from __future__ import annotations

import json
import random
import sys
import time
from collections import deque
from fractions import Fraction
from typing import Callable, Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))

from adversary import (
    asymmetric_trap_instances,
    evolve_worst_case,
    qin_table1_instance,
)
from baseline import (
    Allocation,
    CostMatrix,
    Dinic,
    brbi,
    bundle_cost,
    efx_ratio,
    efx_ratio_exact,
    gm_swap,
    mpb_ratio,
    pef1_ratio,
    prepare_positive_costs,
    qin_baseline,
    verify_partition,
)
from test_non_mfcp import (
    _p_hat,
    _pef1_gm_bridge_norm,
    algo_2A_w_bkv_gm,
    make_2c_poisoned_rowsum,
    make_c_trap,
    make_domino_9group_hard,
    make_gk_da1_db30,
    make_stress_suite,
)
from verify_track_a import (
    make_cascade_instance,
    make_domino_5group,
    make_period2_cycle_instance,
    make_route_a2_tight_gk,
    make_tight_4gk,
)


# ---------------------------------------------------------------------------
# Fast Exact Primal-Dual ER-FPTAS (arXiv:2611.21387, Alg 1 + Sec 2-3)
# ---------------------------------------------------------------------------
def _water_level_caps(w: List[float], caps: List[float], n: int) -> Tuple[float, List[float], List[float]]:
    """Compute unique tau > 0 such that sum_j min(caps[j], tau * w[j]) = n (Lemma lem:entropy)."""
    m = len(w)
    sum_c = sum(caps)
    if sum_c < n - 1e-11:
        raise ValueError(f"Infeasible earning caps: sum(caps)={sum_c} < n={n}")
    if sum_c <= n + 1e-11:
        tau = max(caps[g] / max(1e-30, w[g]) for g in range(m))
        p = [tau * wg for wg in w]
        return tau, p, caps[:]

    order = sorted(range(m), key=lambda g: caps[g] / max(1e-30, w[g]))
    pref_c = 0.0
    rem_w = sum(w)
    tau = n / max(1e-30, rem_w)
    found = False
    for idx, g in enumerate(order):
        if idx > 0:
            pg = order[idx - 1]
            pref_c += caps[pg]
            rem_w -= w[pg]
        if rem_w <= 1e-30:
            break
        cand = (n - pref_c) / rem_w
        lo = caps[order[idx - 1]] / max(1e-30, w[order[idx - 1]]) if idx > 0 else 0.0
        hi = caps[g] / max(1e-30, w[g])
        if lo * (1.0 - 1e-11) <= cand <= hi * (1.0 + 1e-11):
            tot = sum(min(caps[k], cand * w[k]) for k in range(m))
            if abs(tot - n) <= 1e-7 * n:
                tau = max(0.0, cand)
                found = True
                break
    if not found:
        lo_t = 0.0
        hi_t = max(caps[g] / max(1e-30, w[g]) for g in range(m)) * 1.1
        for _ in range(100):
            mid = 0.5 * (lo_t + hi_t)
            if sum(min(caps[k], mid * w[k]) for k in range(m)) < n:
                lo_t = mid
            else:
                hi_t = mid
        tau = 0.5 * (lo_t + hi_t)
    p = [tau * wg for wg in w]
    r = [min(caps[g], p[g]) for g in range(m)]
    return tau, p, r


class ExactDinic:
    """Dinic max-flow with consistent 1e-14/1e-15 thresholds for extreme dynamic range."""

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
                if cap > 1e-14 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        return level[t] >= 0

    def _dfs(self, u: int, t: int, pushed: float, level: List[int], it: List[int]) -> float:
        if pushed <= 1e-15 or u == t:
            return pushed
        adj_u = self.adj[u]
        while it[u] < len(adj_u):
            edge = adj_u[it[u]]
            v = int(edge[0])
            cap = float(edge[1])
            if cap > 1e-14 and level[v] == level[u] + 1:
                tr = self._dfs(v, t, min(pushed, cap), level, it)
                if tr > 1e-15:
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
                if pushed <= 1e-15:
                    break
                flow += pushed
        return flow

    def reachable_from(self, s: int) -> List[bool]:
        vis = [False] * self.n
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for edge in self.adj[u]:
                v = int(edge[0])
                cap = float(edge[1])
                if cap > 1e-14 and not vis[v]:
                    vis[v] = True
                    q.append(v)
        return vis


def _solve_min_cost_log_flow(
    d_sc: CostMatrix,
    q: List[float],
    alpha_init: Optional[List[float]] = None,
) -> Tuple[List[List[float]], List[float], List[float]]:
    """Solve exact min_{b in B(q)} sum b_{ij} log d_{ij} via primal-dual ExactDinic with active-chore jump."""
    n = len(d_sc)
    m = len(d_sc[0])
    alpha = alpha_init[:] if alpha_init is not None else [1.0] * n
    w = [min(d_sc[i][g] / alpha[i] for i in range(n)) for g in range(m)]
    s_node, c_off, a_off, t_node = 0, 1, 1 + m, 1 + m + n
    tol = 1e-10

    def run_dinic(cur_alpha: List[float], cur_w: List[float]) -> Tuple[float, ExactDinic, List[List[Tuple[int, int]]]]:
        dinic = ExactDinic(t_node + 1)
        ca_edges: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        for g in range(m):
            dinic.add_edge(s_node, c_off + g, q[g])
            thr = cur_w[g] * (1.0 + tol)
            for i in range(n):
                if d_sc[i][g] / cur_alpha[i] <= thr:
                    idx = len(dinic.adj[c_off + g])
                    dinic.add_edge(c_off + g, a_off + i, float(n))
                    ca_edges[g].append((i, idx))
        for i in range(n):
            dinic.add_edge(a_off + i, t_node, 1.0)
        F = dinic.max_flow(s_node, t_node)
        return F, dinic, ca_edges

    max_dual_steps = max(200, 40 * n + 100)
    for _ in range(max_dual_steps):
        F, dinic, ca_edges = run_dinic(alpha, w)
        if F >= n - 1e-7:
            b = [[0.0] * m for _ in range(n)]
            for g in range(m):
                for i, idx in ca_edges[g]:
                    sent = float(n) - float(dinic.adj[c_off + g][idx][1])
                    if sent > 0.0:
                        b[i][g] = sent
            return b, alpha, w

        vis = dinic.reachable_from(s_node)
        S = [i for i in range(n) if vis[a_off + i]]
        S_set = set(S)
        non_S = [i for i in range(n) if not vis[a_off + i]]
        C = [g for g in range(m) if vis[c_off + g]]
        if not non_S or not C:
            raise RuntimeError(f"ER min-cost flow dual stalled: F={F} < n={n}")

        C_active = [
            g
            for g in C
            if any(
                i in S_set and (float(n) - float(dinic.adj[c_off + g][idx][1])) > 1e-13
                for i, idx in ca_edges[g]
            )
        ]
        src = C_active if C_active else C
        g_ratios: List[Tuple[float, float]] = []
        for g in src:
            wg = w[g]
            best_g = 0.0
            for k in non_S:
                if d_sc[k][g] / alpha[k] > wg * (1.0 + tol):
                    val = alpha[k] * wg / d_sc[k][g]
                    if val > best_g:
                        best_g = val
            if best_g > 0.0:
                g_ratios.append((best_g, q[g]))

        if not g_ratios and src is C_active:
            for g in C:
                wg = w[g]
                best_g = 0.0
                for k in non_S:
                    if d_sc[k][g] / alpha[k] > wg * (1.0 + tol):
                        val = alpha[k] * wg / d_sc[k][g]
                        if val > best_g:
                            best_g = val
                if best_g > 0.0:
                    g_ratios.append((best_g, q[g]))

        g_ratios.sort(reverse=True)
        if not g_ratios:
            best_b = 0.999999
        elif len(g_ratios) > 8:
            target_q = 0.5 * (n - F)
            acc = 0.0
            cand_b = g_ratios[0][0]
            for val, qg in g_ratios:
                cand_b = val
                acc += qg
                if acc >= target_q:
                    break
            a_try = alpha[:]
            for i in S:
                a_try[i] *= cand_b
            w_try = [min(d_sc[i][g] / a_try[i] for i in range(n)) for g in range(m)]
            F2, din2, _ = run_dinic(a_try, w_try)
            vis2 = din2.reachable_from(s_node)
            S2 = {i for i in range(n) if vis2[a_off + i]}
            if F2 >= n - 1e-7 or (F2 >= F - 1e-9 and S2.issubset(S_set)):
                best_b = cand_b
            else:
                best_b = g_ratios[0][0]
        else:
            best_b = g_ratios[0][0]

        if best_b >= 1.0 - 1e-14:
            best_b = 0.999999
        for i in S:
            alpha[i] *= best_b
        ma = max(alpha)
        if ma > 1e6 or ma < 1e-6:
            alpha = [a / ma for a in alpha]
        w = [min(d_sc[i][g] / alpha[i] for i in range(n)) for g in range(m)]

    raise RuntimeError("ER min-cost flow dual exceeded max_dual_steps")


def er_fptas(
    c_hat: CostMatrix,
    caps: List[float],
    delta: float = 0.04,
    max_iters: int = 300,
) -> Dict[str, object]:
    """Compute delta-approximate ER equilibrium (p, b_hat, q, alpha) for arbitrary feasible caps."""
    n = len(c_hat)
    m = len(c_hat[0])
    # Scaling each agent row by 1/min(row) preserves all MPB conditions and shifts log-cost by constant
    row_mins = [max(1e-30, min(c_hat[i])) for i in range(n)]
    d_sc = [[c_hat[i][g] / row_mins[i] for g in range(m)] for i in range(n)]

    _, _, q = _water_level_caps([1.0] * m, caps, n)
    alpha = [1.0] * n
    b_hat = [[0.0] * m for _ in range(n)]
    p = [0.0] * m
    r = q[:]
    iters = 0
    for it in range(max_iters):
        iters = it + 1
        b, alpha, w = _solve_min_cost_log_flow(d_sc, q, alpha)
        _, p, r = _water_level_caps(w, caps, n)
        b_hat = [[b[i][g] * (r[g] / max(1e-18, q[g])) for g in range(m)] for i in range(n)]
        e_hat = [sum(b_hat[i]) for i in range(n)]
        if max(abs(ei - 1.0) for ei in e_hat) <= delta:
            break
        q = r

    # Recover true unscaled alpha corresponding to c_hat (alpha_true[i] * w[g] <= c_hat[i][g])
    alpha_true = [alpha[i] * row_mins[i] for i in range(n)]
    return {
        "p": p,
        "b": b_hat,
        "q": r,
        "alpha": alpha_true,
        "iters": iters,
    }


def _cancel_bipartite_cycles_fast(b: List[List[float]]) -> Tuple[List[List[float]], List[set[int]], List[set[int]]]:
    """Fast 2-core peeling + cycle cancellation in bipartite payment graph."""
    n = len(b)
    m = len(b[0])
    b_work = [row[:] for row in b]
    adj_a: List[set[int]] = [set() for _ in range(n)]
    adj_c: List[set[int]] = [set() for _ in range(m)]
    for i in range(n):
        for g in range(m):
            if b_work[i][g] > 1e-12:
                adj_a[i].add(g)
                adj_c[g].add(i)

    # Identify active vertices after iterative degree-1 peeling (leaves never appear in cycles)
    deg_a = [len(adj_a[i]) for i in range(n)]
    deg_c = [len(adj_c[g]) for g in range(m)]
    in_core_a = [True] * n
    in_core_c = [True] * m
    q_peel: deque[Tuple[str, int]] = deque()
    for i in range(n):
        if deg_a[i] <= 1:
            in_core_a[i] = False
            q_peel.append(("a", i))
    for g in range(m):
        if deg_c[g] <= 1:
            in_core_c[g] = False
            q_peel.append(("c", g))
    while q_peel:
        kind, u = q_peel.popleft()
        if kind == "a":
            for g in adj_a[u]:
                if in_core_c[g]:
                    deg_c[g] -= 1
                    if deg_c[g] <= 1:
                        in_core_c[g] = False
                        q_peel.append(("c", g))
        else:
            for i in adj_c[u]:
                if in_core_a[i]:
                    deg_a[i] -= 1
                    if deg_a[i] <= 1:
                        in_core_a[i] = False
                        q_peel.append(("a", i))

    core_agents = [i for i in range(n) if in_core_a[i]]
    while core_agents:
        found = False
        parent_map: Dict[Tuple[str, int], Optional[Tuple[str, int]]] = {}
        for start_i in core_agents:
            if not in_core_a[start_i] or ("a", start_i) in parent_map:
                continue
            parent_map[("a", start_i)] = None
            stack: List[Tuple[str, int, Optional[Tuple[str, int]]]] = [("a", start_i, None)]
            cyc: Optional[List[Tuple[str, int]]] = None
            while stack and cyc is None:
                kind, u, par = stack.pop()
                if kind == "a":
                    nbrs = [("c", g) for g in adj_a[u] if in_core_c[g]]
                else:
                    nbrs = [("a", i) for i in adj_c[u] if in_core_a[i]]
                for nb in nbrs:
                    if nb == par:
                        continue
                    if nb in parent_map:
                        path = [(kind, u)]
                        cur: Optional[Tuple[str, int]] = (kind, u)
                        while cur is not None and cur != nb:
                            cur = parent_map[cur]
                            if cur is not None:
                                path.append(cur)
                        if cur == nb and len(path) >= 4:
                            cyc = path
                            break
                    else:
                        parent_map[nb] = (kind, u)
                        stack.append((nb[0], nb[1], (kind, u)))
            if cyc is not None:
                found = True
                even_e: List[Tuple[int, int]] = []
                odd_e: List[Tuple[int, int]] = []
                for idx in range(len(cyc)):
                    u = cyc[idx]
                    v = cyc[(idx + 1) % len(cyc)]
                    edge = (u[1], v[1]) if u[0] == "a" else (v[1], u[1])
                    if idx % 2 == 0:
                        even_e.append(edge)
                    else:
                        odd_e.append(edge)
                min_e = min(b_work[i][g] for i, g in even_e)
                min_o = min(b_work[i][g] for i, g in odd_e)
                drop_e, add_e, eps = (even_e, odd_e, min_e) if min_e <= min_o else (odd_e, even_e, min_o)
                for i, g in drop_e:
                    b_work[i][g] -= eps
                    if b_work[i][g] <= 1e-12:
                        b_work[i][g] = 0.0
                        adj_a[i].discard(g)
                        adj_c[g].discard(i)
                for i, g in add_e:
                    b_work[i][g] += eps
                    adj_a[i].add(g)
                    adj_c[g].add(i)
                break
        if not found:
            break
        core_agents = [i for i in core_agents if len(adj_a[i]) >= 2]
    return b_work, adj_a, adj_c


def er_rounding(
    p: List[float],
    b: List[List[float]],
    cap_cut: float | List[float] = 0.5,
    c_hat: Optional[CostMatrix] = None,
    alpha_er: Optional[List[float]] = None,
) -> Allocation:
    """Algorithm alg:rounding from Murhekar (arXiv:2611.21387)."""
    n = len(b)
    m = len(b[0])
    b_work, adj_a, adj_c = _cancel_bipartite_cycles_fast(b)
    # Ensure every chore has at least one payment edge (guards extreme dynamic-range underflow)
    for g in range(m):
        if not adj_c[g]:
            best_i = max(range(n), key=lambda i: b_work[i][g])
            if b_work[best_i][g] <= 0.0 and c_hat is not None:
                if alpha_er is not None:
                    best_i = min(range(n), key=lambda i: c_hat[i][g] / max(1e-30, alpha_er[i]))
                elif p[g] > 0.0:
                    best_i = min(range(n), key=lambda i: c_hat[i][g] / p[g])
            adj_c[g].add(best_i)
            adj_a[best_i].add(g)
            b_work[best_i][g] = max(b_work[best_i][g], 1e-11)

    vis_a = [False] * n
    vis_c = [False] * m
    parent_c = [-1] * m
    children_a: List[List[int]] = [[] for _ in range(n)]
    children_c: List[List[int]] = [[] for _ in range(m)]
    bfs_agents: List[int] = []

    for root in range(n):
        if vis_a[root]:
            continue
        vis_a[root] = True
        q = deque([("a", root)])
        while q:
            kind, u = q.popleft()
            if kind == "a":
                bfs_agents.append(u)
                for g in sorted(adj_a[u]):
                    if not vis_c[g]:
                        vis_c[g] = True
                        parent_c[g] = u
                        children_a[u].append(g)
                        q.append(("c", g))
            else:
                for i in sorted(adj_c[u]):
                    if not vis_a[i]:
                        vis_a[i] = True
                        children_c[u].append(i)
                        q.append(("a", i))

    H_set = {
        g
        for g in range(m)
        if p[g] > (cap_cut[g] if isinstance(cap_cut, list) else cap_cut) + 1e-12
    }
    X: Allocation = [[] for _ in range(n)]
    assigned = [False] * m

    # Phase 1: leaf chores
    for g in range(m):
        if len(children_c[g]) == 0:
            owner = parent_c[g]
            if owner == -1:
                owner = max(range(n), key=lambda i: b_work[i][g])
            X[owner].append(g)
            assigned[g] = True

    # Phase 2: BFS over agents
    for i in bfs_agents:
        pi = sum(p[g] for g in X[i])
        rem_L = [g for g in children_a[i] if not assigned[g] and g not in H_set]
        rem_H = [g for g in children_a[i] if not assigned[g] and g in H_set]
        if pi > 1.0 + 1e-12:
            for g in rem_H:
                ch = children_c[g]
                target = max(ch, key=lambda h: b_work[h][g])
                X[target].append(g)
                assigned[g] = True
        for g in sorted(rem_L, key=lambda g: p[g]):
            if pi + p[g] <= 1.0 + 1e-12:
                X[i].append(g)
                assigned[g] = True
                pi += p[g]
            else:
                ch = children_c[g]
                target = ch[0]
                X[target].append(g)
                assigned[g] = True

    # Phase 3 & 4: remaining H chores
    adj_rem: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for g in range(m):
        if not assigned[g]:
            ch = children_c[g]
            target = max(ch, key=lambda h: b_work[h][g])
            u = parent_c[g]
            adj_rem[u].append((target, g))
            adj_rem[target].append((u, g))

    vis_rem = [False] * n
    for r0 in range(n):
        if not adj_rem[r0] or vis_rem[r0]:
            continue
        comp: List[int] = []
        q = deque([r0])
        vis_rem[r0] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for v, _ in adj_rem[u]:
                if not vis_rem[v]:
                    vis_rem[v] = True
                    q.append(v)
        root_h = max(comp, key=lambda u: sum(p[g] for g in X[u]))
        q = deque([root_h])
        seen_t = {root_h}
        while q:
            u = q.popleft()
            for v, g in adj_rem[u]:
                if v not in seen_t:
                    seen_t.add(v)
                    X[v].append(g)
                    assigned[g] = True
                    q.append(v)

    verify_partition(X, n, m)
    return X


def murhekar_threshold_gm(
    c_hat: CostMatrix,
    X: Allocation,
    p: List[float],
    delta: float = 0.04,
    cutoff: float = 0.5,
    weak_n0: bool = False,
) -> Allocation:
    """Algorithm alg:threshold + GM chore swaps (Murhekar 2611.21387, Sec 3.4)."""
    n = len(c_hat)
    m = len(c_hat[0])
    if any(len(b) == 0 for b in X):
        return X

    H = [g for g in range(m) if p[g] > cutoff + 1e-12]
    H_set = set(H)
    owner_of = [-1] * m
    for i in range(n):
        for g in X[i]:
            owner_of[g] = i

    lam = (3.0 + 2.0 * delta) / (1.0 - 2.0 * delta)
    t = cutoff - delta
    if t <= 0.0:
        t = 1e-9
    E = set(H)
    R = [[g for g in X[i] if g not in H_set] for i in range(n)]

    def res_val(idx_a: int) -> float:
        if not weak_n0:
            return sum(p[g] for g in R[idx_a])
        # Weak N_0 only bounds p_hat(R_i) when R_i stays in N_0, but A still needs R_i <= (lam-1)t
        return sum(p[g] for g in R[idx_a])

    u = [res_val(i) for i in range(n)]
    A = {i for i in range(n) if u[i] <= (lam - 1.0) * t + 1e-12}
    D = {i for i in range(n) if u[i] < t - 1e-12}

    guard = 0
    while len(E) > len(A) and guard < 4 * (n + m + 5):
        guard += 1
        eq_j = [j for j in E if abs(p[j] - t) <= 1e-12]
        if eq_j:
            j = eq_j[0]
            E.remove(j)
            ow = owner_of[j]
            R[ow].append(j)
            u[ow] = res_val(ow)
        else:
            cands = [p[j] for j in E] + [u[i] / (lam - 1.0) for i in range(n) if i not in A]
            if not cands:
                break
            t_next = min(cands)
            if t_next <= t + 1e-14:
                t_next = t + 1e-12
            t = t_next
        A = {i for i in range(n) if u[i] <= (lam - 1.0) * t + 1e-12}
        D = {i for i in range(n) if u[i] < t - 1e-12}

    NH_list = list(D)
    for i in sorted(A):
        if len(NH_list) >= len(E):
            break
        if i not in D:
            NH_list.append(i)
    if len(NH_list) != len(E):
        return _pef1_gm_bridge_norm(c_hat, X, p)

    N0_list = [i for i in range(n) if i not in set(NH_list)]
    Y = [R[i][:] for i in range(n)]
    for ag, j in zip(NH_list, sorted(E)):
        Y[ag].append(j)
    if any(len(b) == 0 for b in Y):
        return X

    gamma = [min(c_hat[i][g] / p[g] for g in range(m)) for i in range(n)]
    d_scaled = [[c_hat[i][g] / gamma[i] for g in range(m)] for i in range(n)]
    return gm_swap(d_scaled, Y, N0_list, NH_list, lam=lam + 1e-7)


# ---------------------------------------------------------------------------
# Implemented Algorithms
# ---------------------------------------------------------------------------
def algo_murhekar_2611(costs: CostMatrix, delta: float = 0.04, brbi_3n: bool = False) -> Tuple[Allocation, Dict[str, object]]:
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1", "iters": 0}
    limit = 3 * n if brbi_3n else 2 * n
    if m <= limit:
        return brbi(costs, k=1), {"branch": f"BRBI_{limit//n}n", "iters": 0}

    c_hat, _ = prepare_positive_costs(costs, 0.02)
    cert = er_fptas(c_hat, [0.5] * m, delta=delta)
    p: List[float] = cert["p"]  # type: ignore[assignment]
    b: List[List[float]] = cert["b"]  # type: ignore[assignment]
    X_rnd = er_rounding(p, b, 0.5, c_hat=c_hat, alpha_er=cert["alpha"])  # type: ignore[arg-type]
    X_out = murhekar_threshold_gm(c_hat, X_rnd, p, delta=delta, cutoff=0.5)
    verify_partition(X_out, n, m)
    return X_out, {"branch": "Murhekar_ER", "iters": cert["iters"]}


def algo_b1_adaptcap_er(costs: CostMatrix, delta: float = 0.04) -> Tuple[Allocation, Dict[str, object]]:
    """Track (B1): Two-pass adaptive non-uniform caps in Murhekar ER-FPTAS."""
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1"}
    if m <= 3 * n:
        return brbi(costs, k=1), {"branch": "BRBI_3n"}

    c_hat, _ = prepare_positive_costs(costs, 0.02)
    cert1 = er_fptas(c_hat, [0.5] * m, delta=delta)
    p1: List[float] = cert1["p"]  # type: ignore[assignment]
    b1: List[List[float]] = cert1["b"]  # type: ignore[assignment]
    X1_rnd = er_rounding(p1, b1, 0.5, c_hat=c_hat, alpha_er=cert1["alpha"])  # type: ignore[arg-type]
    X1 = murhekar_threshold_gm(c_hat, X1_rnd, p1, delta=delta, cutoff=0.5)

    # Pass 2: lower caps to 0.35 on chores in [0.40, 0.56] if sum(caps) >= n
    caps2 = [0.35 if 0.40 <= p1[g] <= 0.56 else 0.50 for g in range(m)]
    if sum(caps2) < n + 0.05 * n:
        # Scale up only the 0.35 entries uniformly if feasible, or fallback to 0.5
        need = n * 1.05 - sum(0.50 for g in range(m) if not (0.40 <= p1[g] <= 0.56))
        cnt = sum(1 for g in range(m) if 0.40 <= p1[g] <= 0.56)
        if cnt > 0:
            c_new = min(0.50, max(0.35, need / cnt))
            caps2 = [c_new if 0.40 <= p1[g] <= 0.56 else 0.50 for g in range(m)]
        if sum(caps2) < n + 1e-6:
            caps2 = [0.50] * m

    cert2 = er_fptas(c_hat, caps2, delta=delta)
    p2: List[float] = cert2["p"]  # type: ignore[assignment]
    b2: List[List[float]] = cert2["b"]  # type: ignore[assignment]
    X2_rnd = er_rounding(p2, b2, caps2, c_hat=c_hat, alpha_er=cert2["alpha"])  # type: ignore[arg-type]
    X2_gm = _pef1_gm_bridge_norm(c_hat, X2_rnd, p2)
    X2_thr = murhekar_threshold_gm(c_hat, X2_rnd, p2, delta=delta, cutoff=min(caps2))

    best_X = min([X1, X2_rnd, X2_gm, X2_thr], key=lambda X: efx_ratio(costs, X))
    verify_partition(best_X, n, m)
    return best_X, {"branch": "B1_AdaptCap", "iters1": cert1["iters"], "iters2": cert2["iters"]}


def algo_b2_weak_split_er(costs: CostMatrix, delta: float = 0.04) -> Tuple[Allocation, Dict[str, object]]:
    """Track (B2): Weakly-EFX-friendly threshold + cross-group private-chore splitting from ER."""
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"branch": "n=1"}
    if m <= 3 * n:
        return brbi(costs, k=1), {"branch": "BRBI_3n"}

    c_hat, _ = prepare_positive_costs(costs, 0.02)
    cert = er_fptas(c_hat, [0.5] * m, delta=delta)
    p: List[float] = cert["p"]  # type: ignore[assignment]
    b: List[List[float]] = cert["b"]  # type: ignore[assignment]
    X_rnd = er_rounding(p, b, 0.5, c_hat=c_hat, alpha_er=cert["alpha"])  # type: ignore[arg-type]
    X_base = murhekar_threshold_gm(c_hat, X_rnd, p, delta=delta, cutoff=0.5)

    # Attempt cross-group split: move cheapest private chores from heaviest EFX violator onto lightest agents
    X_split = [bundle[:] for bundle in X_base]
    for _ in range(4 * n):
        cur_r = efx_ratio(costs, X_split)
        if cur_r <= 2.334:
            break
        # Find worst violator
        worst_i = -1
        worst_j = -1
        worst_r = 1.0
        b_costs = [[bundle_cost(c_hat[i], X_split[j]) for j in range(n)] for i in range(n)]
        for i in range(n):
            if len(X_split[i]) <= 1:
                continue
            vals = [c_hat[i][g] for g in X_split[i]]
            lhs = sum(vals) - min(vals)
            j = min((h for h in range(n) if h != i), key=lambda h: b_costs[i][h])
            r = float("inf") if b_costs[i][j] <= 0 else lhs / b_costs[i][j]
            if r > worst_r:
                worst_r, worst_i, worst_j = r, i, j
        if worst_i < 0 or len(X_split[worst_i]) <= 2:
            break
        # Try splitting small chores of worst_i onto light agents (including cross-group recipients!)
        small_pool = sorted(X_split[worst_i], key=lambda g: c_hat[worst_i][g])
        # Keep max-cost chore in worst_i or split a prefix onto light agents minimizing EFX
        best_cand = None
        best_cr = cur_r - 1e-9
        # Try moving 1 chore or half of small chores onto cheapest recipients
        tgts = sorted((k for k in range(n) if k != worst_i), key=lambda k: b_costs[worst_i][k])[:4]
        for tj in tgts:
            # Move half of small_pool (up to len//2 chores that tj likes or at least improves global ratio)
            cand_move = sorted(small_pool[:-1], key=lambda g: c_hat[tj][g] / max(1e-12, c_hat[worst_i][g]))
            for take_k in [1, max(1, len(cand_move) // 2)]:
                moved = cand_move[:take_k]
                if not moved:
                    continue
                X_try = [bundle[:] for bundle in X_split]
                m_set = set(moved)
                X_try[worst_i] = [g for g in X_try[worst_i] if g not in m_set]
                X_try[tj].extend(moved)
                r_try = efx_ratio(costs, X_try)
                if r_try < best_cr:
                    best_cr = r_try
                    best_cand = X_try
        if best_cand is not None:
            X_split = best_cand
        else:
            break

    # Also test simultaneous cross-group split when an allocation has small bundles vs 1.5 bundles:
    # pair top-half cheapest bundles with top-half costliest donors and transfer half of small chores simultaneously
    if efx_ratio(costs, X_split) > 2.4:
        for key_fn in [lambda i: sum(p[g] for g in X_split[i]), lambda i: len(X_split[i])]:
            order_by = sorted(range(n), key=key_fn)
            half = n // 2
            if half >= 1:
                X_sim = [bundle[:] for bundle in X_split]
                for idx in range(half):
                    rec = order_by[idx]
                    don = order_by[n - 1 - idx]
                    if len(X_sim[don]) >= 4:
                        don_max = max(X_sim[don], key=lambda g: p[g])
                        smalls = sorted([g for g in X_sim[don] if g != don_max], key=lambda g: c_hat[rec][g])
                        take = smalls[: len(smalls) // 2]
                        t_set = set(take)
                        X_sim[don] = [g for g in X_sim[don] if g not in t_set]
                        X_sim[rec].extend(take)
                if efx_ratio(costs, X_sim) < efx_ratio(costs, X_split):
                    X_split = X_sim

    best_X = X_split if efx_ratio(costs, X_split) < efx_ratio(costs, X_base) else X_base
    verify_partition(best_X, n, m)
    return best_X, {"branch": "B2_WeakSplit"}


def _certified_2a_core(
    costs: CostMatrix,
    alpha: float = 1.25,
    warm_er: bool = False,
    max_iters: Optional[int] = None,
) -> Tuple[Allocation, Dict[str, object]]:
    """Track (B3): Certified 2A_w_bkv_gm with BRBI<=3n, exact zero perturbation, optional ER warm-start."""
    n = len(costs)
    m = len(costs[0])
    if n == 1:
        return [list(range(m))], {"iters": 0, "tr": 0, "wj": 0, "bfs2": 0, "pef1": 1.0, "mpb": 1.0, "certified": True}
    if m <= 3 * n:
        return brbi(costs, k=1), {"iters": 0, "tr": 0, "wj": 0, "bfs2": 0, "pef1": 1.0, "mpb": 1.0, "certified": True}

    # B3b.5 exact zero perturbation: nonzero rows min_pos -> 1.0, zeros -> xi = eps/(32m)
    c_hat, _ = prepare_positive_costs(costs, 1e-5)
    phi = 0.6180339887498949
    e_const = 0.7182818284590452
    c_nd = [
        [c_hat[i][g] * (1.0 + 1e-7 * (((i * m + g + 1) * phi + (i + 1) * e_const) % 1.0)) for g in range(m)]
        for i in range(n)
    ]

    er_iters = 0
    if warm_er:
        cert = er_fptas(c_nd, [0.5] * m, delta=0.05)
        er_iters = int(cert["iters"])  # type: ignore[arg-type]
        alpha_er: List[float] = cert["alpha"]  # type: ignore[assignment]
        w = [1.0 / max(1e-30, a) for a in alpha_er]
        mw = max(w)
        w = [wi / mw for wi in w]
        p = [min(w[i] * c_nd[i][g] for i in range(n)) for g in range(m)]
        X = er_rounding(cert["p"], cert["b"], 0.5, c_hat=c_nd, alpha_er=alpha_er)  # type: ignore[arg-type]
        # Snap any chore with tiny primal-dual tolerance slack onto exact 1-MPB owner
        owner_of = [-1] * m
        for i in range(n):
            for g in X[i]:
                owner_of[g] = i
        for g in range(m):
            ow = owner_of[g]
            if w[ow] * c_nd[ow][g] > p[g] * (1.0 + 1e-13):
                bi = min(range(n), key=lambda i: w[i] * c_nd[i][g])
                X[ow].remove(g)
                X[bi].append(g)
                owner_of[g] = bi
    else:
        w = [1.0] * n
        p = [0.0] * m
        X = [[] for _ in range(n)]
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
    bp = [sum(p[g] for g in X[i]) for i in range(n)]
    limit_iters = max_iters if max_iters is not None else max(60000, 20 * n * m)
    tr = 0
    wj = 0
    bfs2_cnt = 0
    iters = 0
    certified = False

    # Track fixed-weight cycles in BFS 2 if any ever occur
    seen_fixed_w: set[Tuple[Tuple[int, ...], ...]] = set()

    for it in range(limit_iters):
        iters = it + 1
        rho = min(bp)
        tol_r = rho * 1e-12
        viol_set = {i for i in range(n) if len(X[i]) >= 2 and _p_hat(p, X[i]) > alpha * rho + tol_r}
        if not viol_set:
            certified = all(len(b) > 0 for b in X)
            if certified:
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
                bp[snd] -= p[gmv]
                bp[rec] += p[gmv]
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
                state = tuple(tuple(sorted(b)) for b in X)
                if state in seen_fixed_w:
                    break
                seen_fixed_w.add(state)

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
                        # Terminate BFS 2 only on actual violators (eliminates non-violator cycles)
                        if owner in viol_set:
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
                        bp[snd] -= p[gmv]
                        bp[rec] += p[gmv]
                    tr += 1
                    bfs2_cnt += 1
                    continue
                break

            seen_fixed_w.clear()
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
            bp = [sum(p[g] for g in X[i]) for i in range(n)]
            tight_adj = build_tight()
            wj += 1

    # Re-check certification strictly
    rho_end = min(sum(p[g] for g in X[i]) for i in range(n))
    pef1_end = pef1_ratio(p, X)
    mpb_end = mpb_ratio(c_nd, p, X)
    certified = (rho_end > 0.0) and (pef1_end <= alpha + 1e-6) and (mpb_end <= 1.0 + 1e-6)

    X_gm = _pef1_gm_bridge_norm(c_nd, X, p)
    X_out = X if efx_ratio(costs, X) <= efx_ratio(costs, X_gm) else X_gm
    verify_partition(X_out, n, m)
    return X_out, {
        "er_iters": er_iters,
        "iters": iters,
        "tr": tr,
        "wj": wj,
        "bfs2": bfs2_cnt,
        "pef1": pef1_end,
        "mpb": mpb_end,
        "certified": certified,
    }


# ---------------------------------------------------------------------------
# New Targeted Sub-3 Adversarial Gadgets (B1, B2, B3)
# ---------------------------------------------------------------------------
def make_diag_b3a_cyclic(M: int = 131072) -> CostMatrix:
    """Cyclic B3a counterexample breaking fixed max_iters=15000 literal 2A_w_bkv_gm."""
    return [
        [float(M + g) for g in range(M)],
        [float(M + ((g + 1) % M)) for g in range(M)],
    ]


def make_diag_exact_er_gk(r: int = 40, D: int = 30, eta: float = 0.002, delta0: float = 0.005) -> CostMatrix:
    """Exact-ER-legal fixed-support GK family (splits L into 1/2 and 1/(2r); forbids A-merges)."""
    q = 0.5 - eta
    P = 1.0 - q / r
    n = 2 * r
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    # Group A: r-1 shared chores of 1/2, plus 2 private chores per a of (1/2, 1/(2r))
    for _ in range(r - 1):
        chores.append((0.5, set(range(r)), {}))
    for a in range(r):
        for piece in [0.5, 1.0 / (2.0 * r)]:
            ov = {b: (1.0 + delta0) * piece for b in range(r, 2 * r)}
            chores.append((piece, {a}, ov))
    # Group B: Q of price q, plus D private chores per b summing to P
    chores.append((q, set(range(r, 2 * r)), {}))
    for b in range(r, 2 * r):
        for _ in range(D):
            chores.append((P / D, {b}, {}))
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1e5 * pg)
    return c


def make_ce_b1_escape61(r: int = 30, D: int = 30, eta: float = 0.002, delta0: float = 0.004) -> CostMatrix:
    """B1 counterexample: Group C shared chores have Pass-1 price 0.61 (outside [0.40, 0.56] cap band)."""
    n = 2 * r
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    LA = 0.50 + 1.0 / (2.0 * r)
    # Group C (0..r-1): r-1 shared chores at 0.61, r private bundles of D tiny chores summing to LA
    for _ in range(r - 1):
        chores.append((0.61, set(range(r)), {}))
    for a in range(r):
        ov = {b: (1.0 + delta0) * (LA / D) for b in range(r, 2 * r)}
        for _ in range(D):
            chores.append((LA / D, {a}, ov))
    # Group B (r..2r-1): Q at 0.498, r private bundles of D tiny chores summing to 1 - 0.498/r
    q = 0.5 - eta
    P = 1.0 - q / r
    chores.append((q, set(range(r, 2 * r)), {}))
    for b in range(r, 2 * r):
        for _ in range(D):
            chores.append((P / D, {b}, {}))
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1e5 * pg)
    return c


def make_ce_b1_band40(r: int = 30, D: int = 30) -> CostMatrix:
    """B1 counterexample: capping >= 0.40 at 0.35 induces 1.35 / 0.355 -> 3.80 overshoot if unchecked."""
    n = 2 * r
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    # Group A: r-1 shared chores of 0.45, plus r private bundles of D tiny chores summing to 0.55
    for _ in range(r - 1):
        chores.append((0.45, set(range(r)), {}))
    for a in range(r):
        for _ in range(D):
            chores.append((0.55 / D, {a}, {}))
    # Group B: 1 shared chore Q=0.45, plus r private bundles summing to 1 - 0.45/r
    P = 1.0 - 0.45 / r
    chores.append((0.45, set(range(r, 2 * r)), {}))
    for b in range(r, 2 * r):
        for _ in range(D):
            chores.append((P / D, {b}, {}))
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1e5 * pg)
    return c


def make_bfs2_stress(n: int = 8, m: int = 40) -> CostMatrix:
    """Construct connected near-tie instance with large singletons + small chores to exercise BFS 2."""
    rng = random.Random(777)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g in range(m):
        base = 5.0 if g < n // 2 else 0.3
        for i in range(n):
            c[i][g] = base * (1.0 + rng.uniform(0.0, 0.02))
    return c


# ---------------------------------------------------------------------------
# Iteration-Maximizing Evolutionary Stress Test for 2A
# ---------------------------------------------------------------------------
def evolve_2a_iters(n: int = 5, m: int = 16, steps: int = 250, seed: int = 303) -> Dict[str, object]:
    rng = random.Random(seed)
    best_c = [[10.0 ** rng.uniform(-3, 3) for _ in range(m)] for _ in range(n)]
    _, best_info = _certified_2a_core(best_c, alpha=1.25, warm_er=False)
    best_it = int(best_info["iters"])  # type: ignore[arg-type]
    worst_efx = 1.0
    uncertified = 0
    for _ in range(steps):
        cand = [row[:] for row in best_c]
        for _ in range(rng.randint(1, 4)):
            i = rng.randrange(n)
            j = rng.randrange(m)
            cand[i][j] = max(1e-6, min(1e6, cand[i][j] * (10.0 ** rng.uniform(-1.5, 1.5))))
        X, inf = _certified_2a_core(cand, alpha=1.25, warm_er=False)
        r = efx_ratio(cand, X)
        worst_efx = max(worst_efx, r)
        if not inf["certified"]:
            uncertified += 1
        if int(inf["iters"]) > best_it:  # type: ignore[arg-type]
            best_it = int(inf["iters"])  # type: ignore[arg-type]
            best_c = cand
            best_info = inf
    return {
        "best_iters": best_it,
        "best_info": best_info,
        "worst_efx_seen": worst_efx,
        "uncertified": uncertified,
    }


def main() -> None:
    t_all = time.time()

    # Build full 576 static suite from test_non_mfcp + 6 new sub-3 gadgets
    explicit_576: List[Tuple[str, CostMatrix]] = [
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
        explicit_576.append((f"Table1_r{r_val}", qin_table1_instance(r=r_val, t=0.003, D=20 * r_val)))
    explicit_576.extend(asymmetric_trap_instances())
    suite_576 = explicit_576 + make_stress_suite(seed=202612)

    sub3_gadgets: List[Tuple[str, CostMatrix]] = [
        ("Diag_B3a_M2000", make_diag_b3a_cyclic(2000)),
        ("Diag_B3a_M131072", make_diag_b3a_cyclic(131072)),
        ("Diag_ExactER_GK_r40", make_diag_exact_er_gk(r=40, D=30)),
        ("CE_B1_escape61_r30", make_ce_b1_escape61(r=30, D=30)),
        ("CE_B1_band40_r30", make_ce_b1_band40(r=30, D=30)),
        ("CE_BFS2_stress", make_bfs2_stress(n=8, m=40)),
    ]

    print(f"Suite size: 576-base={len(suite_576)}, new-sub3-gadgets={len(sub3_gadgets)}", flush=True)

    # First run targeted probe on the 6 new Sub-3 gadgets across all 8 algorithms
    gadget_algos: List[Tuple[str, Callable[[CostMatrix], Allocation], bool]] = [
        ("Qin_baseline", lambda c: qin_baseline(c, eps=0.02)[0], True),
        ("Murhekar_2611", lambda c: algo_murhekar_2611(c, delta=0.04, brbi_3n=False)[0], True),
        ("Murhekar_BRBI3n", lambda c: algo_murhekar_2611(c, delta=0.04, brbi_3n=True)[0], False),
        ("B1_AdaptCap_ER", lambda c: algo_b1_adaptcap_er(c, delta=0.04)[0], True),
        ("B2_WeakSplit_ER", lambda c: algo_b2_weak_split_er(c, delta=0.04)[0], True),
        ("2A_w_bkv(1.25)", lambda c: algo_2A_w_bkv_gm(c, alpha=1.25, max_iters=15000)[0], True),
        ("B3_2A_certified(1.25)", lambda c: _certified_2a_core(c, alpha=1.25, warm_er=False)[0], False),
        ("B3_2A_ER_warm(1.25)", lambda c: _certified_2a_core(c, alpha=1.25, warm_er=True)[0], True),
    ]

    print("\n=== 1. TARGETED SUB-3 GADGET MATRIX ===", flush=True)
    gadget_results: Dict[str, Dict[str, float]] = {}
    for aname, fn, run_m131k in gadget_algos:
        gadget_results[aname] = {}
        row_str = f"{aname:21s}"
        for gname, mat in sub3_gadgets:
            if gname == "Diag_B3a_M131072" and not run_m131k:
                # Pure 2A without ER warm-start does ~65k*262k ops on M=131072; mark analytically
                gadget_results[aname][gname] = -1.0
                row_str += f" | {gname}:SKIP(>65k)"
                continue
            t0 = time.time()
            try:
                X = fn(mat)
                verify_partition(X, len(mat), len(mat[0]))
                r = efx_ratio(mat, X)
            except Exception as exc:
                r = float("inf")
                print(f"  [ERR] {aname} on {gname}: {exc}", flush=True)
            gadget_results[aname][gname] = round(r, 4) if r < 1e9 else float("inf")
            row_str += f" | {gname}:{gadget_results[aname][gname]:.4f}({time.time()-t0:.1f}s)"
        print(row_str, flush=True)

    # Full 576 static + 500 evolutionary benchmark
    print("\n=== 2. FULL 576-STATIC + 500-EVO BENCHMARK ===", flush=True)
    bench_algos: List[Tuple[str, Callable[[CostMatrix], Tuple[Allocation, Dict[str, object]]]]] = [
        ("Murhekar_2611", lambda c: algo_murhekar_2611(c, delta=0.04, brbi_3n=False)),
        ("Murhekar_BRBI3n", lambda c: algo_murhekar_2611(c, delta=0.04, brbi_3n=True)),
        ("B1_AdaptCap_ER", lambda c: algo_b1_adaptcap_er(c, delta=0.04)),
        ("B2_WeakSplit_ER", lambda c: algo_b2_weak_split_er(c, delta=0.04)),
        ("B3_2A_certified(1.25)", lambda c: _certified_2a_core(c, alpha=1.25, warm_er=False)),
        ("B3_2A_ER_warm(1.25)", lambda c: _certified_2a_core(c, alpha=1.25, warm_er=True)),
    ]

    full_results: Dict[str, Dict[str, object]] = {}
    key_names = {
        "CE1_period2_cycle",
        "CE2_cascade_D25",
        "CE3_cascade_D40",
        "CE4_tight_GK_r40",
        "CE4b_4gk_tight_r40",
        "CE5_domino_5group",
        "Domino_9group_hard",
        "GK_Da1_Db30",
        "Table1_r12",
    }

    for aname, fn_full in bench_algos:
        t0 = time.time()
        worst_static = 1.0
        worst_case = ""
        zero_worst = 1.0
        ge_25 = 0
        ge_28 = 0
        ge_30 = 0
        errors = 0
        uncertified = 0
        max_iters = 0
        max_wj = 0
        max_bfs2 = 0
        key_scores: Dict[str, float] = {}

        for sname, c in suite_576:
            try:
                X, info = fn_full(c)
                verify_partition(X, len(c), len(c[0]))
                r = efx_ratio(c, X)
                if "certified" in info and not info["certified"]:
                    uncertified += 1
                max_iters = max(max_iters, int(info.get("iters", 0)))  # type: ignore[arg-type]
                max_wj = max(max_wj, int(info.get("wj", 0)))  # type: ignore[arg-type]
                max_bfs2 = max(max_bfs2, int(info.get("bfs2", 0)))  # type: ignore[arg-type]
            except Exception as exc:
                errors += 1
                r = float("inf")
                if errors <= 3:
                    print(f"  [ERR] {aname} on {sname}: {exc}", flush=True)

            if sname in key_names:
                key_scores[sname] = round(r, 4) if r < 1e9 else float("inf")
            if r > worst_static:
                worst_static = r
                worst_case = sname
            if "fam4" in sname and r < float("inf") and r > zero_worst:
                zero_worst = r
            if r >= 2.5 - 1e-9:
                ge_25 += 1
            if r >= 2.8 - 1e-9:
                ge_28 += 1
            if r >= 3.0 - 1e-9:
                ge_30 += 1

        def evo_fn(c: CostMatrix) -> Allocation:
            try:
                return fn_full(c)[0]
            except Exception:
                alloc = [[] for _ in range(len(c))]
                alloc[0] = list(range(len(c[0])))
                return alloc

        evo1_r, _ = evolve_worst_case(evo_fn, n=4, m=12, steps=250, seed=101)
        evo2_r, _ = evolve_worst_case(evo_fn, n=5, m=16, steps=250, seed=202)
        overall = max(worst_static, evo1_r, evo2_r)
        dt = time.time() - t0
        full_results[aname] = {
            "static_worst": worst_static,
            "static_worst_case": worst_case,
            "zero_worst": zero_worst,
            "ge_2.5": ge_25,
            "ge_2.8": ge_28,
            "ge_3.0": ge_30,
            "errors": errors,
            "uncertified": uncertified,
            "max_iters": max_iters,
            "max_wj": max_wj,
            "max_bfs2": max_bfs2,
            "evo_4_12_250": evo1_r,
            "evo_5_16_250": evo2_r,
            "overall": overall,
            "time_s": round(dt, 2),
            "key_scores": key_scores,
        }
        print(
            f"{aname:21s} | static={worst_static:7.4f} ({worst_case:18s}) | zero={zero_worst:6.4f} | "
            f"err={errors} unc={uncertified} >=2.5:{ge_25:2d} >=2.8:{ge_28:2d} >=3.0:{ge_30:2d} | "
            f"evo={max(evo1_r, evo2_r):6.4f} | overall={overall:7.4f} | it={max_iters} wj={max_wj} bfs2={max_bfs2} | {dt:5.1f}s",
            flush=True,
        )

    print("\n=== 3. ITERATION-MAXIMIZING EVOLUTIONARY STRESS TEST ON 2A ===", flush=True)
    evo_iter_res = evolve_2a_iters(n=5, m=16, steps=250, seed=303)
    print(f"Evo max-iters (5,16,250 steps): {evo_iter_res}", flush=True)

    out = {
        "suite_576_count": len(suite_576),
        "sub3_gadgets_count": len(sub3_gadgets),
        "evo_steps_per_algo": 500,
        "gadget_results": gadget_results,
        "full_results": full_results,
        "evo_iter_stress": evo_iter_res,
        "elapsed_s": round(time.time() - t_all, 2),
    }
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "sub3_results.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved sub3_results.json", flush=True)


if __name__ == "__main__":
    main()
