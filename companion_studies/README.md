# Companion Computational Studies (Chores EFX)

Alongside the main formally verified theorem (**`n = 3, m = 9` exact additive chores EFX**), this folder preserves two self-contained empirical/computational investigations from the same research sprint. These are **explicitly separated** from the proven `m = 9` theorem and carry their own exact Python `fractions.Fraction` verification scripts.

## 1. `lower_bounds/` — Additive Lower Bounds & Exact 1-EFX Search (`n = 3..7`)

- [`TRACK3_VERDICT.md`](lower_bounds/TRACK3_VERDICT.md): Complete experimental report and algebraic proof notes.
- [`efx_solver.hpp`](lower_bounds/efx_solver.hpp): Symmetry-aware exact C++ integer branch-and-bound solver.
- [`verify_track3.py`](lower_bounds/verify_track3.py): Independent exact `fractions.Fraction` verifier.
- **Key Findings** (strictly positive integer chore costs $c_{i,g} \ge 1$):
  - **3-Agent Counterexample Search ($m \in \{9, 10, 11, 12\}$)**: `0` counterexamples found ($\alpha^* \le 1$) across `1,495,872` exact evaluations spanning general, identical-ordering (IDO), and targeted perturbation attacks around minimum-solution instances (`min_1EFX_count = 1..2`).
  - **Qin et al. `4x10` Reproduction & LP Rigidity**: Verified at $\alpha^* = \frac{10000001}{9069653} \approx 1.10257813$ and shown to be an isolated LP local maximum across $1{,}536$ near-optimal allocations.
  - **Independent Cubic Lower-Bound Family**: $x^3 + 6x^2 - 6x - 2 = 0$ ($\gamma_3 \approx 1.10083043$), realized by mirror-symmetric `6x14` ($\frac{605913}{550415} \approx 1.10082937$) and asymmetric `5x12` ($\frac{5067381}{4603345} \approx 1.10080409$), plus `7x16` ($\frac{436027}{410329} \approx 1.06262779$).

## 2. `sub3_approximation/` — Breaking the `3-EFX` Barrier Analysis

- [`TRACK_B_SUB3_VERDICT.md`](sub3_approximation/TRACK_B_SUB3_VERDICT.md): Structural analysis of the `3`-EFX bottleneck in `arXiv:2611.07468` (Qin et al.) and `arXiv:2611.21387` (Murhekar).
- [`verify_sub3.py`](sub3_approximation/verify_sub3.py) & [`sub3_results.json`](sub3_approximation/sub3_results.json): Deterministic benchmark suite across `582` static adversarial tests and `500` evolutionary steps.
- **Key Findings & Honest Open Gap**:
  - Identified structural tight instances forcing uniform-cap MFCP / ER rounding to hit `3` (e.g., `Diag_ExactER_GK_r40`).
  - Constructed repaired hybrid algorithm `B3_2A_ER_warm(1.25)` achieving `<= 2.2147`-EFX across all `582` adversarial tests (`0` errors, `0` cases `>= 2.5`) and `<= 1.9918` across `500` evolutionary steps.
  - **Open Theoretical Gap**: Termination transfer bound $T$ remains open, so this is an empirical/structural diagnostic rather than an unconditional polynomial-time `< 3`-EFX theorem.
