"""Track A comprehensive verification and adversarial red-team suite.

Evaluates `algo_A2_dual3way_beta_half` (lam=2.5, 2.3, 2.0), `algo_A1_dual3way_beta_gt_half`,
`algo_A3_strict_mpb_rebal_plus_apr`, `qin_baseline`, and `candidate2_three_way_swap_apr`
across >= 500 adversarial instances including:
- Explicit minimal counterexamples (Period-2 infinite cycle, shrinking-singleton cascades)
- GOD_KILLER & Route (A-II) (1+t)-MPB / pEF1 lower-bound witnesses
- 5-Group Domino cascade
- Qin Table 1 & Suite B asymmetric traps
- >= 500 diverse random + zero-entry instances
- >= 500-step targeted evolutionary adversarial search
"""

from __future__ import annotations

import json
import time
from fractions import Fraction
from typing import Callable, Dict, List, Tuple

from adversary import (
    asymmetric_trap_instances,
    evolve_worst_case,
    generate_random_suite,
    qin_table1_instance,
)
from baseline import (
    Allocation,
    CostMatrix,
    apr,
    bundle_cost,
    decompose_packets_k1,
    efx_ratio,
    efx_ratio_exact,
    mfcp,
    mpb_ratio,
    pef1_ratio,
    prepare_positive_costs,
    qin_baseline,
    ssr,
    verify_partition,
)
from candidates import candidate2_three_way_swap_apr
from phase2_chores import (
    _dual_3way_move,
    _residual_1,
    algo_A1_dual3way_beta_gt_half,
    algo_A2_dual3way_beta_half,
    algo_A3_strict_mpb_rebal_plus_apr,
    make_god_killer,
)


def make_period2_cycle_instance(D0: int = 4, D3: int = 11) -> CostMatrix:
    """Minimal n=7, m=27 (for D0=4, D3=11) Period-2 infinite-cycle counterexample for A2_dual3way."""
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    chores.append((0.365, {0, 1}, {2: 0.368}))           # Q_1: ping-pong chore
    chores.append((0.349, {3, 5}, {0: 0.366, 2: 100.0})) # 5_chore: hated singleton on agent 2
    for _ in range(D0):
        val = (1.0 - 0.01 * 0.365) / D0
        chores.append((val, {0}, {2: 1.01 * val}))
    for _ in range(2):
        chores.append(((1.0 - 0.99 * 0.365) / 2.0, {1}, {}))
    for _ in range(D3):
        chores.append(((1.0 - 0.01 * 0.349) / D3, {3}, {}))
    for _ in range(2):
        chores.append(((1.0 - 0.99 * 0.349) / 2.0, {5}, {}))
    chores.append((0.498, {2}, {6: 1.05 * 0.498}))
    chores.append((0.498, {4}, {}))
    chores.append((0.498, {6}, {4: 1.05 * 0.498, 3: 0.499}))
    chores.append((0.505, {4, 6}, {2: 1.05 * 0.505}))
    chores.append((0.504, {4, 6}, {}))
    chores.append((0.520, {2, 6}, {}))

    n = 7
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1000.0 * pg)
    return c


def make_cascade_instance(D0: int = 25) -> CostMatrix:
    """n=5 shrinking-singleton cascade forcing > 3*n Dual-3Way steps and ratio >= 3.75 (D0=25) or 7.50 (D0=40)."""
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    chores.append((0.35, {0, 1}, {}))
    p_tiny = 0.9965 / D0
    for _ in range(D0):
        chores.append((p_tiny, {0}, {}))
    for _ in range(2):
        chores.append((0.32675, {1}, {2: 1.05 * 0.32675, 3: 1.05 * 0.32675, 4: 1.05 * 0.32675}))
    for _ in range(5):
        chores.append((0.498 / 5, {2}, {1: 1.05 * (0.498 / 5), 3: 1.05 * (0.498 / 5), 4: 1.05 * (0.498 / 5)}))
    for _ in range(5):
        chores.append((0.498 / 5, {3}, {1: 1.05 * (0.498 / 5), 2: 1.05 * (0.498 / 5)}))
    for _ in range(5):
        chores.append((0.498 / 5, {4}, {1: 1.05 * (0.498 / 5), 2: 1.05 * (0.498 / 5), 3: 1.05 * (0.498 / 5)}))
    chores.append((0.505, {2, 3}, {0: 0.507, 4: 0.51}))
    chores.append((0.504, {2, 3}, {0: 0.507}))
    chores.append((0.520, {3, 4}, {1: 0.525, 2: 1.05 * 0.520}))

    n = 5
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1000.0 * pg)
    return c


def make_domino_5group(r_A: int = 20, r_B: int = 20, D: int = 20) -> CostMatrix:
    """MFCP-balanced 5-Group Domino (A, B0..B3) triggering shrinking-singleton cascade directly from SSR."""
    beta = 0.502
    zs = [0.495, 0.44, 0.35, 0.20]
    n = r_A + len(zs) * r_B
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    L = 1.0 - (r_A - 1) * beta / r_A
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


def make_route_a2_tight_gk(r: int = 40, D: int = 30, eta: float = 0.002, delta0: float = 0.005) -> CostMatrix:
    """Two-group instance proving Route (A-II) impossibility: every (1+t)-MPB alloc (t < delta0) has pEF1 >= ~2 and EFX >= ~2.9."""
    rho = 0.5 - eta
    L = 1.0 - (r - 1) * 0.5 / r
    P = 1.0 - rho / r
    n = 2 * r
    chores: List[Tuple[float, set[int], Dict[int, float]]] = []
    for a in range(r):
        for _ in range(D):
            ov = {b: (1.0 + delta0) * (L / D) for b in range(r, 2 * r)}
            chores.append((L / D, {a}, ov))
    for _ in range(r - 1):
        chores.append((0.5, set(range(r)), {}))
    for b in range(r, 2 * r):
        for _ in range(D):
            chores.append((P / D, {b}, {}))
    chores.append((rho, set(range(r, 2 * r)), {}))

    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, elig, ov) in enumerate(chores):
        for i in range(n):
            c[i][g] = ov[i] if i in ov else (pg if i in elig else 1e5 * pg)
    return c


def make_tight_4gk(r: int = 40, D: int = 30, Q_price: float = 0.499, delta0: float = 0.004) -> CostMatrix:
    """Four-group GOD_KILLER (3 incompatible A-groups + 1 B-group) stalling Qin, A3, and C2_3way."""
    n = 4 * r
    beta = 0.501
    L = 1.0 - (r - 1) * 0.500 / r
    q_Q = min(Q_price, beta)
    P = 1.0 - q_Q / r
    chores: List[Tuple[float, int, int | None]] = []
    for gid in range(3):
        for offset in range(r):
            for _ in range(D):
                chores.append((L / D, gid, gid * r + offset))
        for _ in range(r - 1):
            chores.append((0.500, gid, None))
    for offset in range(r):
        for _ in range(D):
            chores.append((P / D, 3, 3 * r + offset))
    chores.append((Q_price, 3, None))
    m = len(chores)
    c: CostMatrix = [[0.0] * m for _ in range(n)]
    for g, (pg, gid, owner) in enumerate(chores):
        for i in range(n):
            igid = i // r
            if owner is not None:
                if i == owner:
                    c[i][g] = pg
                elif igid == gid and gid < 3:
                    c[i][g] = (1.0 + delta0) * pg
                elif igid == 3 and gid < 3:
                    c[i][g] = (1.0 + delta0) * pg
                else:
                    c[i][g] = 1e5 * pg
            else:
                if igid == gid:
                    c[i][g] = pg
                elif igid == 3 and gid < 3:
                    c[i][g] = (1.0 + delta0) * pg
                else:
                    c[i][g] = 1e5 * pg
    return c


def trace_a2_unbounded(costs: CostMatrix, lam: float = 2.5, t: float = 0.002, eps: float = 0.02, max_steps: int = 200) -> Dict[str, object]:
    """Run A2_dual3way with cycle detection and unbounded step trace."""
    n = len(costs)
    m = len(costs[0])
    c_hat, _ = prepare_positive_costs(costs, eps)
    beta = 0.5 + t
    cert = mfcp(c_hat, t=t, beta=beta)
    p: List[float] = cert["p"]  # type: ignore[assignment]
    Y = ssr(p, cert["q"], cert["w"], beta=beta)  # type: ignore[arg-type]
    S, K = decompose_packets_k1(Y, p, beta=beta)
    X = apr(c_hat, S, K, lam=lam, k=1)

    seen: Dict[Tuple[Tuple[int, ...], ...], int] = {}
    max_intermediate = efx_ratio(costs, X)
    cycle_info = None
    steps = 0
    for step in range(max_steps):
        state = tuple(tuple(sorted(b)) for b in X)
        if state in seen:
            cycle_info = (seen[state], step, step - seen[state])
            break
        seen[state] = step
        viol = None
        worst_r = lam + 1e-9
        for i in range(n):
            if len(X[i]) <= 1:
                continue
            lhs = _residual_1(c_hat[i], X[i])
            j = min((h for h in range(n) if h != i), key=lambda h: bundle_cost(c_hat[i], X[h]))
            rhs = bundle_cost(c_hat[i], X[j])
            r = float("inf") if rhs <= 0.0 else lhs / rhs
            if r > worst_r:
                worst_r = r
                viol = (i, j)
        if viol is None:
            break
        steps += 1
        heavy_i, light_j = viol
        Q = max(X[heavy_i], key=lambda g: p[g])
        _dual_3way_move(c_hat, p, X, heavy_i, light_j, Q)
        max_intermediate = max(max_intermediate, efx_ratio(costs, X))

    return {
        "steps": steps,
        "cycle": cycle_info,
        "final_ratio": efx_ratio(costs, X),
        "max_intermediate": max_intermediate,
    }


def exact_fraction_ratio(costs: CostMatrix, alloc: Allocation) -> str:
    """Convert float matrix to exact decimal Fractions and compute exact rational EFX ratio."""
    fracs = [[Fraction(str(round(x, 12))) for x in row] for row in costs]
    r = efx_ratio_exact(fracs, alloc)
    return f"{float(r):.6f} ({r.numerator}/{r.denominator})"


def main() -> None:
    t_start = time.time()
    print("=== 1. EXPLICIT MINIMAL COUNTEREXAMPLES & STRUCTURAL PROBES ===", flush=True)

    ce1 = make_period2_cycle_instance(D0=4, D3=11)
    ce2 = make_cascade_instance(D0=25)
    ce3 = make_cascade_instance(D0=40)
    ce4_gk35 = make_god_killer(r=35, D=15, Q_price=0.499)
    ce4_a2_tight = make_route_a2_tight_gk(r=40, D=30, eta=0.002, delta0=0.005)
    ce4_4gk_tight = make_tight_4gk(r=40, D=30, Q_price=0.499, delta0=0.004)
    ce5_domino = make_domino_5group(r_A=20, r_B=20, D=20)

    for label, mat in [
        ("CE1_period2_cycle(n=7,m=27)", ce1),
        ("CE2_cascade(n=5,m=46)", ce2),
        ("CE3_cascade(n=5,m=61)", ce3),
    ]:
        print(f"\n[{label}]", flush=True)
        for lam in [2.5, 2.3, 2.0]:
            X, _ = algo_A2_dual3way_beta_half(mat, lam=lam)
            verify_partition(X, len(mat), len(mat[0]))
            tr = trace_a2_unbounded(mat, lam=lam, max_steps=100)
            r_float = efx_ratio(mat, X)
            r_exact = exact_fraction_ratio(mat, X)
            print(
                f"  A2(lam={lam}): ratio={r_float:.4f}, exact={r_exact}, "
                f"unbounded_steps={tr['steps']}, cycle={tr['cycle']}, max_inter={tr['max_intermediate']:.4f}",
                flush=True,
            )

    print("\n[CE4_route_AII_lower_bound(r=40,D=30,eta=0.002,delta0=0.005)]", flush=True)
    cert_a2 = mfcp(ce4_a2_tight, t=0.0005, beta=0.5005)
    Y_a2 = ssr(cert_a2["p"], cert_a2["q"], cert_a2["w"], beta=0.5005)  # type: ignore[arg-type]
    S_a2, K_a2 = decompose_packets_k1(Y_a2, cert_a2["p"], beta=0.5005)  # type: ignore[arg-type]
    X_a2_qin = apr(ce4_a2_tight, S_a2, K_a2, lam=3.01, k=1)
    print(
        f"  MFCP+SSR+APR (1+t)-MPB: mpb={mpb_ratio(ce4_a2_tight, cert_a2['p'], X_a2_qin):.4f}, "  # type: ignore[arg-type]
        f"pEF1={pef1_ratio(cert_a2['p'], X_a2_qin):.4f}, EFX={efx_ratio(ce4_a2_tight, X_a2_qin):.4f}",  # type: ignore[arg-type]
        flush=True,
    )
    for nm, fn in [
        ("Qin_baseline", lambda c: qin_baseline(c, eps=0.02)[0]),
        ("A1(0.60,0.55)", lambda c: algo_A1_dual3way_beta_gt_half(c, beta=0.60, theta=0.55)[0]),
        ("A2(2.5)", lambda c: algo_A2_dual3way_beta_half(c, lam=2.5)[0]),
        ("A3_strictMPB", lambda c: algo_A3_strict_mpb_rebal_plus_apr(c)[0]),
        ("C2_3way(2.0)", lambda c: candidate2_three_way_swap_apr(c, target_lam=2.0, polish=True)[0]),
    ]:
        X_r = fn(ce4_a2_tight)
        print(f"  {nm:15s} on tight GK: EFX = {efx_ratio(ce4_a2_tight, X_r):.4f}", flush=True)

    print("\n[CE4b_4group_tight_GK(r=40,D=30,Q=0.499,delta0=0.004)]", flush=True)
    for nm, fn in [
        ("Qin_baseline", lambda c: qin_baseline(c, eps=0.02)[0]),
        ("A3(t=0.001)", lambda c: algo_A3_strict_mpb_rebal_plus_apr(c, t=0.001)[0]),
        ("C2(2.0,t=0.001)", lambda c: candidate2_three_way_swap_apr(c, target_lam=2.0, t=0.001, polish=True)[0]),
        ("A2(2.5,t=0.001)", lambda c: algo_A2_dual3way_beta_half(c, lam=2.5, t=0.001)[0]),
    ]:
        X_r = fn(ce4_4gk_tight)
        print(f"  {nm:16s}: EFX = {efx_ratio(ce4_4gk_tight, X_r):.4f}", flush=True)

    print("\n[CE5_domino_5group(n=100,m=2023)]", flush=True)
    tr_dom = trace_a2_unbounded(ce5_domino, lam=2.5, max_steps=100)
    print(
        f"  A2(2.5) trace: steps={tr_dom['steps']}, max_intermediate={tr_dom['max_intermediate']:.4f}, "
        f"final={tr_dom['final_ratio']:.4f}",
        flush=True,
    )
    X_a1_dom, _ = algo_A1_dual3way_beta_gt_half(ce5_domino, beta=0.60, theta=0.55)
    print(f"  A1(0.60,0.55) on Domino: EFX = {efx_ratio(ce5_domino, X_a1_dom):.4f}", flush=True)

    # === 2. >= 500 ADVERSARIAL INSTANCE BENCHMARK ===
    print("\n=== 2. >= 500 ADVERSARIAL INSTANCE SUITE ===", flush=True)
    suite: List[Tuple[str, CostMatrix]] = []
    suite.append(("CE1_period2_cycle", ce1))
    suite.append(("CE2_cascade_D25", ce2))
    suite.append(("CE3_cascade_D40", ce3))
    suite.append(("CE4_tight_GK_r40", ce4_a2_tight))
    suite.append(("CE4b_4gk_tight_r40", ce4_4gk_tight))
    suite.append(("GK_0.495_r10", make_god_killer(r=10, D=15, Q_price=0.495)))
    suite.append(("GK_100.0_r10", make_god_killer(r=10, D=15, Q_price=100.0)))
    suite.append(("GK_0.499_r35", ce4_gk35))
    suite.append(("CE5_domino_5group", ce5_domino))
    for r_val in [2, 3, 5, 8, 12]:
        suite.append((f"Table1_r{r_val}", qin_table1_instance(r=r_val, t=0.003, D=20 * r_val)))
    suite.extend(asymmetric_trap_instances())
    # 500 diverse random instances including exact-zero instances (fam4 = 100 exact-zero instances)
    suite.extend(generate_random_suite(seed=20261208, count=500))
    print(f"Total static adversarial instances in suite: {len(suite)}", flush=True)

    algos: List[Tuple[str, Callable[[CostMatrix], Allocation]]] = [
        ("Qin_baseline", lambda c: qin_baseline(c, eps=0.02)[0]),
        ("A1(0.60,0.55)", lambda c: algo_A1_dual3way_beta_gt_half(c, beta=0.60, theta=0.55)[0]),
        ("A2(lam=2.5)", lambda c: algo_A2_dual3way_beta_half(c, lam=2.5)[0]),
        ("A2(lam=2.3)", lambda c: algo_A2_dual3way_beta_half(c, lam=2.3)[0]),
        ("A2(lam=2.0)", lambda c: algo_A2_dual3way_beta_half(c, lam=2.0)[0]),
        ("A3_strictMPB", lambda c: algo_A3_strict_mpb_rebal_plus_apr(c)[0]),
    ]

    summary: Dict[str, Dict[str, object]] = {}
    for name, fn in algos:
        t0 = time.time()
        worst_r = 1.0
        worst_case = ""
        violations_ge_3 = 0
        violations_ge_28 = 0
        zero_worst = 1.0
        for sname, c in suite:
            X = fn(c)
            verify_partition(X, len(c), len(c[0]))
            r = efx_ratio(c, X)
            if r > worst_r:
                worst_r = r
                worst_case = sname
            if "fam4" in sname and r > zero_worst:
                zero_worst = r
            if r >= 3.0 - 1e-9:
                violations_ge_3 += 1
            if r >= 2.8 - 1e-9:
                violations_ge_28 += 1

        # 500+ evolutionary search steps
        evo1_r, _ = evolve_worst_case(fn, n=4, m=12, steps=300, seed=101)
        evo2_r, _ = evolve_worst_case(fn, n=5, m=16, steps=300, seed=202)
        overall = max(worst_r, evo1_r, evo2_r)
        dt = time.time() - t0
        summary[name] = {
            "static_count": len(suite),
            "static_worst": worst_r,
            "static_worst_case": worst_case,
            "zero_worst": zero_worst,
            "violations_ge_2.8": violations_ge_28,
            "violations_ge_3.0": violations_ge_3,
            "evo_4_12_300": evo1_r,
            "evo_5_16_300": evo2_r,
            "overall": overall,
            "time_s": round(dt, 2),
        }
        print(
            f"{name:14s} | static={worst_r:9.4f} ({worst_case:18s}) | zero={zero_worst:6.4f} | "
            f">=2.8:{violations_ge_28:2d} >=3.0:{violations_ge_3:2d} | "
            f"evo={max(evo1_r, evo2_r):7.4f} | overall={overall:9.4f} | {dt:4.1f}s",
            flush=True,
        )

    out = {
        "total_static_instances": len(suite),
        "total_evo_steps_per_algo": 600,
        "summary": summary,
        "ce1_matrix_dims": [len(ce1), len(ce1[0])],
        "ce2_matrix_dims": [len(ce2), len(ce2[0])],
        "ce3_matrix_dims": [len(ce3), len(ce3[0])],
        "ce1_costs": ce1,
        "ce2_costs": ce2,
        "elapsed_s": round(time.time() - t_start, 2),
    }
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "verify_track_a_results.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved results to verify_track_a_results.json", flush=True)


if __name__ == "__main__":
    main()
