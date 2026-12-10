"""Adversarial test suites and evolutionary worst-case search for chore EFX."""

from __future__ import annotations

import random
from typing import Callable, Dict, List, Tuple

from baseline import Allocation, CostMatrix, efx_ratio


def qin_table1_instance(r: int, t: float = 0.0001, D: int | None = None) -> CostMatrix:
    """Reconstruct Qin et al. (arXiv:2611.07468) Table 1 tightness instance for k=1."""
    if D is None:
        D = 100 * r
    n = 2 * r
    beta = 0.5 + t
    rho = 0.5 - 2.0 * t
    sigma = 1.0 + 2.0 * t

    L = 1.0 - beta + beta / r
    e_A = L / D
    P = 1.0 - rho / r
    h = rho
    e_B = P / D

    chores: List[Tuple[float, set[int]]] = []
    group_A = set(range(r))
    group_B = set(range(r, 2 * r))

    for i in range(r):
        for _ in range(D):
            chores.append((e_A, {i}))
    for _ in range(r - 1):
        chores.append((beta, group_A))
    for i in range(r, 2 * r):
        for _ in range(D):
            chores.append((e_B, {i}))
    chores.append((h, group_B))

    m = len(chores)
    costs: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, Tg) in enumerate(chores):
        for i in range(n):
            costs[i][g] = pg if i in Tg else sigma * pg
    return costs


def asymmetric_trap_instances() -> List[Tuple[str, CostMatrix]]:
    """Suite B: Asymmetric high-cost traps and boundary rounding gadgets."""
    cases: List[Tuple[str, CostMatrix]] = []

    # B1: 3-agent asymmetric trap: agent 0 gets ~1/2, agent 1 & 2 split high bundle with tiny chores,
    # agent 0 has massive cost on B's bundle (1e6) or just above MPB (1.005).
    for big_mult in [1.005, 2.0, 1e6]:
        chores = [
            (0.49, {0}),
            (0.01, {0}),  # wait, let agent 0 have 0.501 tiny chores and 1 large
        ]
        # Clean 4-agent version where A={0,1}, B={2,3}:
        # Group A has 1 public chore of 0.51 and private tiny chores summing to 0.49 each.
        # Group B has 1 public chore of 0.495 and private tiny chores summing to 0.7525 each -> wait: sum B = 2*0.7525 + 0.495 = 2.0!
        # Then in MFCP, A gets 1+1, B gets 1+1! After SSR, one of A gets 0.49 (no public), one of B gets 0.7525+0.495 = 1.2475!
        # Wait: let's build several variations with 0.5 - eps and 0.5 + eps chores.
        m_tiny = 10
        chores_b = []
        for i in [0, 1]:
            for _ in range(m_tiny):
                chores_b.append((0.745 / m_tiny, {i}))
        chores_b.append((0.51, {0, 1}))
        for i in [2, 3]:
            for _ in range(m_tiny):
                chores_b.append((0.755 / m_tiny, {i}))
        chores_b.append((0.49, {2, 3}))
        m = len(chores_b)
        c = [[0.0] * m for _ in range(4)]
        for g, (pg, Tg) in enumerate(chores_b):
            for i in range(4):
                c[i][g] = pg if i in Tg else big_mult * pg
        cases.append((f"trap_4ag_mult_{big_mult}", c))

    # B2: 3-agent trap with 1 public chore of 0.499, 2 public chores of 0.501
    for mult in [1.01, 10.0, 1000.0]:
        chores3 = []
        # Agent 0,1 share a 0.501 chore, private 0.7495 each
        for i in [0, 1]:
            for _ in range(8):
                chores3.append((0.7495 / 8, {i}))
        chores3.append((0.501, {0, 1}))
        # Agent 2 has 0.499 public-to-{2}? Wait, if 1 agent, capped sum = 1.0
        for _ in range(8):
            chores3.append((0.501 / 8, {2}))
        chores3.append((0.499, {2}))
        m = len(chores3)
        c = [[0.0] * m for _ in range(3)]
        for g, (pg, Tg) in enumerate(chores3):
            for i in range(3):
                c[i][g] = pg if i in Tg else mult * pg
        cases.append((f"trap_3ag_mult_{mult}", c))

    # B3: All-equal except 1 cheap trap + high packets
    for n, m in [(3, 9), (4, 12), (5, 15)]:
        c = [[1.0] * m for _ in range(n)]
        # First n+1 chores are expensive 10.0, except each agent dislikes others' expensive chores
        for g in range(n + 1):
            for i in range(n):
                c[i][g] = 10.0 if (g % n == i) else 100.0
        # Remaining small chores cost 1.0 for owner, 1.01 for others
        for g in range(n + 1, m):
            owner = g % n
            for i in range(n):
                c[i][g] = 1.0 if i == owner else 1.01
        cases.append((f"high_pkt_trap_n{n}_m{m}", c))

    # B4: Qin-like 3-group asymmetric (some nu=0 heavy, some nu=1, some nu=2)
    for mult in [1.005, 50.0]:
        chores_mix = []
        # Agent 0: 10 chores of 0.145 -> sum 1.45 (nu=0!)
        for _ in range(10):
            chores_mix.append((0.145, {0}))
        # Agent 1: 1 chore of 0.55 (capped 0.50), 1 chore of 0.55 (capped 0.50) -> capped 1.0, total 1.10
        # Wait: make agent 1 share two 0.502 chores with agent 2, plus tiny chores
        for i in [1, 2]:
            for _ in range(5):
                chores_mix.append((0.498 / 5, {i}))
        chores_mix.append((0.502, {1, 2}))
        chores_mix.append((0.502, {1, 2}))
        # Agent 3: capped 0.55? Give agent 3 and 0 one shared chore of 0.51? No, keep 0 isolated so 0 gets 0.55?
        # Wait: let agent 3 have 0.501 public with {0,3} and 0 has 10 * 0.0998 = 0.998 -> if 3 gets 0.501, 0 gets 0.998!
        # Let's add agent 3 & 4 splitting 0.51 + tiny
        for i in [3, 4]:
            for _ in range(5):
                chores_mix.append((0.745 / 5, {i}))
        chores_mix.append((0.51, {3, 4}))
        m = len(chores_mix)
        c = [[0.0] * m for _ in range(5)]
        for g, (pg, Tg) in enumerate(chores_mix):
            for i in range(5):
                c[i][g] = pg if i in Tg else mult * pg
        cases.append((f"mixed_5ag_mult_{mult}", c))

    return cases


def generate_random_suite(seed: int = 20261208, count: int = 320) -> List[Tuple[str, CostMatrix]]:
    """Suite C: Diverse random instances (>= 300) across scales, distributions, and zeros."""
    rng = random.Random(seed)
    cases: List[Tuple[str, CostMatrix]] = []

    configs = [
        (3, 7, 15),
        (3, 10, 20),
        (4, 9, 25),
        (4, 14, 25),
        (5, 11, 28),
        (6, 13, 30),
        (8, 17, 36),
    ]

    per_family = count // 5
    for fam_idx in range(5):
        for k in range(per_family):
            n, m_lo, m_hi = configs[k % len(configs)]
            m = rng.randint(m_lo, m_hi)
            c: CostMatrix = [[0.0] * m for _ in range(n)]

            if fam_idx == 0:
                # Log-uniform over [1, 1e5]
                for i in range(n):
                    for g in range(m):
                        c[i][g] = 10.0 ** rng.uniform(0.0, 5.0)
            elif fam_idx == 1:
                # Bimodal / clustered: tiny [1, 3] and huge [100, 1000]
                for g in range(m):
                    is_big = rng.random() < 0.35
                    for i in range(n):
                        c[i][g] = rng.uniform(100.0, 1000.0) if is_big else rng.uniform(1.0, 3.0)
            elif fam_idx == 2:
                # Identical ordering with multiplicative perturbations
                base = sorted((10.0 ** rng.uniform(0.0, 3.0) for _ in range(m)), reverse=True)
                for i in range(n):
                    for g in range(m):
                        c[i][g] = base[g] * rng.uniform(0.85, 1.35)
            elif fam_idx == 3:
                # Sparse low-cost / near-disjoint support
                for g in range(m):
                    pg = rng.uniform(0.5, 50.0)
                    deg = rng.randint(1, max(1, n // 2))
                    elig = set(rng.sample(range(n), deg))
                    for i in range(n):
                        c[i][g] = pg * rng.uniform(0.95, 1.05) if i in elig else pg * rng.uniform(1.5, 100.0)
            else:
                # Instances with exact zeros
                for i in range(n):
                    for g in range(m):
                        if rng.random() < 0.25:
                            c[i][g] = 0.0
                        else:
                            c[i][g] = float(rng.randint(1, 50))
            cases.append((f"rand_fam{fam_idx}_{k}_n{n}_m{m}", c))

    return cases


def evolve_worst_case(
    algo: Callable[[CostMatrix], Allocation],
    n: int,
    m: int,
    steps: int = 300,
    seed: int = 42,
) -> Tuple[float, CostMatrix]:
    """Suite D: Evolutionary / hill-climbing adversary maximizing efx_ratio."""
    rng = random.Random(seed)

    def rand_matrix() -> CostMatrix:
        return [[10.0 ** rng.uniform(-1.0, 3.0) for _ in range(m)] for _ in range(n)]

    best_c = rand_matrix()
    best_r = efx_ratio(best_c, algo(best_c))

    # Start with best of 15 random seeds
    for _ in range(15):
        cand = rand_matrix()
        r = efx_ratio(cand, algo(cand))
        if r > best_r:
            best_r = r
            best_c = cand

    for step in range(steps):
        cand = [row[:] for row in best_c]
        mode = step % 4
        if mode == 0:
            # Pointwise multiplicative tweak
            num_mut = rng.randint(1, max(2, (n * m) // 6))
            for _ in range(num_mut):
                i = rng.randrange(n)
                g = rng.randrange(m)
                cand[i][g] *= 10.0 ** rng.uniform(-0.8, 0.8)
                cand[i][g] = max(1e-4, min(1e6, cand[i][g]))
        elif mode == 1:
            # Column scaling (change price scale of a chore)
            g = rng.randrange(m)
            fac = 10.0 ** rng.uniform(-1.0, 1.0)
            for i in range(n):
                cand[i][g] = max(1e-4, min(1e6, cand[i][g] * fac))
        elif mode == 2:
            # Create near-private / two-tier chore structure
            g = rng.randrange(m)
            owner = rng.randrange(n)
            base = rng.uniform(0.1, 10.0)
            mult = rng.choice([1.02, 1.5, 10.0, 100.0])
            for i in range(n):
                cand[i][g] = base if i == owner else base * mult
        else:
            # Row perturbation
            i = rng.randrange(n)
            for g in range(m):
                cand[i][g] *= rng.uniform(0.5, 2.0)

        try:
            alloc = algo(cand)
            r = efx_ratio(cand, alloc)
            if r > best_r:
                best_r = r
                best_c = cand
        except Exception:
            pass

    return best_r, best_c
