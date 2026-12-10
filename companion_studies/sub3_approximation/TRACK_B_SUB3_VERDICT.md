# Track B Sub-3 EFX Breakthrough Verdict

**Honest Theorem-Level Verdict: `EXACT REMAINING GAP` — We do NOT yet have an unconditional worst-case polynomial-time `< 3`-EFX theorem (`Option (b)`), while our repaired hybrid `B3_2A_ER_warm(1.25)` eliminates all known counterexamples and infinite-cycle bugs, achieving `<= 2.2147`-EFX across ALL `582` static adversarial tests (`0` errors, `0` uncertified, `0` cases `>= 2.5`) and `500` evolutionary steps (`<= 1.9918`).**

All algorithms, new adversarial gadgets, and benchmarks are deterministically reproduced by [verify_sub3.py](verify_sub3.py) with complete outputs saved in [sub3_results.json](sub3_results.json).

---

## 1. Exact Comparison: Murhekar (`arXiv:2611.21387`) vs Qin et al. (`arXiv:2611.07468`) vs `B3_2A_ER_warm`

| Dimension | Qin et al. (`arXiv:2611.07468`) | Murhekar (`arXiv:2611.21387`) | `B3_2A_ER_warm(1.25)` (This Work) |
|---|---|---|---|
| **Small-$m$ regime** | `BRBI(k=1)` for $m \le 2n$ ($1$-EFX); note Qin App. B proves `BRBI` gives $\le 2$-EFX for all $m \le 3n$ | `KMS23`/`GMQ25` for $m \le 2n$ ($1$-EFX) | `BRBI(k=1)` for all **$m \le 3n$** (**proved $\le 2$-EFX** in $O(nm)$) |
| **Fractional relaxation** | `MFCP`: max-flow + min-cut multiplicative weights $v_i$; uniform cap $\beta = 1/2 + t$ | `ER-FPTAS`: mirror ascent on nonconvex `ER-MaxMin` ($V(q) = C(q) - \mathcal{H}(q)$); **arbitrary** feasible caps $c_j > 0$ ($\sum c_j \ge n$), unit earnings $e_i=1$ | Warm-starts via `ER-FPTAS` ($c_j = 1/2, \delta=0.05$) using primal-dual `ExactDinic` + active-chore jump + bisection water-level |
| **MPB & Flow guarantees** | $(1+t)$-approximate MPB; total flow $n$, incomes $\le 1+t/n$ | **Exact** MPB, **exact** capped payouts $q_j = \min(p_j, c_j)$, $\sum q_j = n$, $\widehat{e}_i \in [1-\delta, 1+\delta]$ in $1 + \lceil 4n\log(mR)/\delta^2 \rceil$ flows | **Exact** $1$-MPB invariant on non-degenerate $c_{\text{nd}}$; dynamically escapes equal-weight traps by dropping $w_{R_{\text{all}}}$ |
| **Rounding & Reallocation** | `SSR` (slot matching, $k_i \le 2$) + `APR` (2-pass adaptive packet reallocation, up to 2 swap chores) | `alg:rounding` ($k_i \le 3$ for $\delta>0$, $p(S_i) \le \frac{3}{2}+\delta-\frac{k_i}{2}$, $p(X_i) \ge \frac{1}{2}-\delta$) + `alg:threshold` (flexible $t$ from $\frac{1}{2}-\delta$) + `GM26` chore swaps ($\le n$ swaps) | Fast 2-core `er_rounding` warm-start $\to$ certified `2A` (`BFS 1` + `viol_set`-only `BFS 2` + weight jumps) $\to$ normalized `gm_swap` |
| **Why `3` occurs / barrier** | Tight at $2+1/k=3$ on `Table1` ($I_{1,r}$) & $\mathcal{I}_{\text{GK}}$: cross-group edges blocked at $v_i=1$ | Tight at $\lambda = (3+2\delta)/(1-2\delta)$: uniform cap $\beta$ gives $F(\beta)=\frac{1+\beta}{\min(\beta,1-\beta)} \ge 3$ (min at $\beta=1/2$) + $\mathcal{I}_{\text{GK}}$ | Bypasses $w_i=1$ bottleneck cleanly; achieves `1.0000` on `Diag_B3a_M131072` and `<= 2.2147` overall |
| **Theoretical theorem** | **Proved** $(3+\varepsilon)$-EFX in poly-time | **Proved** $(3+\varepsilon)$-EFX in poly-time ($\delta = \varepsilon/10$) | **Conditional** $(1+\alpha)(1+O(\xi)) \le 2.2501$-EFX on certified termination; **total transfer bound $T$ open** |

### Why `three-efx.tex` (`2611.21387`) Hits `3` Instead of `< 3`
1. **Exact Rounding/Threshold Ratio**: Under uniform cap $c_j = \beta$ and Phase-2 cutoff $1$ (`lem:approx-rounding`), an agent with $k_i = 0$ can receive leaf bundle $1$ plus one parent $L$-chore of price $\beta$, giving $p(S_i) \le 1 + \beta + \delta$, while another agent's minimum price floor is only $\min(\beta, 1-\beta) - \delta$ (either a Phase-4 $H$-chore $> \beta$, a rejected Phase-2 $L$-chore $> 1-\beta$, or tree average $1-\beta-\delta$). Even at $\delta = 0$, the ratio is $F(\beta) = \frac{1+\beta}{\min(\beta, 1-\beta)}$, which equals $1 + 1/\beta$ for $\beta \le 1/2$ and $(1+\beta)/(1-\beta)$ for $\beta \ge 1/2$ — **strictly $\ge 3$ for all $\beta \in (0, 1)$, minimized uniquely at $\beta = 1/2$**.
2. **Structural Equal-Weight Obstruction ($\mathcal{I}_{\text{GK}}$)**: Even at exact ER ($\delta = 0$, $c_j = 1/2$), on $\mathcal{I}_{\text{GK}}$ (`CE4`) and `Diag_ExactER_GK_r40`, $b^*$ gets $P_{b^*} \cup \{Q\}$ ($\approx \frac{3}{2}-\eta$, $D$ tiny chores + $Q = \frac{1}{2}-\eta$) while $a^*$ gets $L_{a^*}$ ($\approx \frac{1}{2}$). Because $Q \le 1/2$ (and even if promoted to $E$), $b^*$ cannot keep $P_{b^*} \cup \{Q\}$ ($\to 3$), cannot swap $Q$ with $a^*$ via 2-way `gm_swap` ($\frac{3/2}{1/2-\eta} > 3$), and cannot merge $L_{a^*}$ inside $A$ when $A$ is internally incompatible (`Diag_ExactER_GK_r40`).

---

## 2. Summary of Structural Counterexample & Rounding Diagnostics
1. **(B1) Adaptive / Non-Uniform Caps**:
   - Proved $F(\beta) \ge 3$ rules out beating `3` via uniform-cap tuning in `three-efx.tex`, and $m > 3n$ alone does not tighten either bound.
   - **Inverse-Cap Lemma**: For *any* nonempty MPB allocation $(X, v)$ (including a $1$-pEF1 witness), setting $c_g = v_g / v(X_i)$ and $s \ge \max_i 1/v(X_i)$ realizes $X$ as a pure-leaf exact unit-earnings ER equilibrium at prices proportional to $v$. Thus non-uniform caps are expressive enough in principle, **but** no polynomial-time cap-selection + pass-2 rounding theorem exists because `ER-MaxMin` is nonconvex.
2. **(B2) Weakly $\lambda$-EFX-Friendly & Splitting**:
   - Clarified `N_0` agents only need $\hat{d}_i(Y_i) \le \lambda \min(\dots)$ without $S_i \cap L_i \neq \emptyset$.
   - Constructed an **exact ER-legal fixed-support GK lower bound** (splitting $L_a$ into $1/2$ and $1/(2r)$ so every chore is $\le 1/2$ and exact ER payouts equal prices): showed **no active/inactive partition $(N_0, N_H)$** on that fixed-support rounding satisfies even `weakly \lambda-EFX-friendly` for $\lambda < 3$ ($\max\{\frac{P+q-P/D}{z}, 1+\frac{P-P/D}{z}\} \to 3$).
   - Showed a **simultaneous cross-group split** (each $a \in A$ takes half of a distinct $b$'s private chores, certified by $w_A = 10^{-5}, w_B = 1$) achieves **$7/3$-EF** (before even removing a chore) on the even-$D$ GK family, without extending to `Domino` or general instances.
3. **(B3a/b) Analysis & Counterexample for `algo_2A_w_bkv_gm`**:
   - **Explicit `B3a` Counterexample**: For $n=2, m=M=131072$ with $d_{1g} = M+g$ and $d_{2g} = M+((g+1) \bmod M)$, `algo_2A_w_bkv_gm(max_iters=15000)` pulls only $1$ chore per iteration, exhausts `15000` iterations uncertified, and falls through to `gm_swap` with **`EFX >= 3.86`** (`12.3229` observed!).
   - **Consecutive Jump Theorem**: In exact arithmetic, because all old min-earners stay in $R$ and each weight jump strictly adds $\ge 1$ outside agent to $R$, **at most $n-1$ consecutive jumps occur between transfers**, giving $\#\text{jumps} \le (n-1)(T+1)$. Thus bounding total transfers $T$ suffices; bounding weight-ratio reversals is unnecessary.
   - **Upward Cost Rounding & Zero Handling**: Rounding costs upward to $(1+\epsilon)^k$ does not bound global states/transfers and introduces ties; however, for zeros, scaling each nonzero row to $\min_+ = 1$ and replacing zeros by $\xi > 0$ with $m\xi < 1/\lambda$ and $\lambda(1+m\xi) < 3$ cleanly preserves strict $< 3$.
4. **(B4) Remaining Search Target**:
   - Stating the open problem cleanly: compute in polynomial bit time a nonempty, price-supported allocation with pEF1 $\alpha < 2$ (plus small distortion keeping $\lambda < 3$).

---

## 3. Critical Bugs & Discoveries Found During Adversarial Verification

1. **Reproduction & Resolution of Cyclic `B3a` Counterexample (`M = 131072`)**:
   - Unmodified `2A_w_bkv(1.25)` (`max_iters=15000`) exhausted its budget at `iters=15000` and returned **`EFX = 12.3229`** (`703.1s`).
   - Replacing `max_iters=15000` with `ER-FPTAS` warm-start (`B3_2A_ER_warm(1.25)`) + active-chore dual acceleration solved `Diag_B3a_M131072` at **`EFX = 1.0000`** in **`54.6s`**.
2. **Discovery & Fix of an Infinite Period-2 `BFS 2` Cycle in `2A`**:
   - When warm-starting `2A` on `CE4b_4gk_tight_r40`, our cycle detector caught an actual **fixed-weight Period-2 infinite cycle** (`it=1988/1989`): because the original `BFS 2` checked `if owner in viol_set or bp[owner] - p[g] > alpha * rho + tol_r:`, it terminated on non-ancestor/ancestor non-violators at depth $\ge 2$ (`19 -> 2 -> 48 -> 2`), executing `a=1` shifts that swapped two `0.017`-chores (`61 <-> 69`) between Agents `2` and `48` forever (`pef1 = 1.2846`).
   - **Fix**: `BFS 2` now terminates **only** on actual violators (`if owner in viol_set:`), reducing `CE4b` `BFS 2` moves from `20` (loop) to `1` (`certified`, `pef1 = 1.2448 <= 1.25`).
3. **Numerical Edge Cases Resolved in `ER-FPTAS`**:
   - Extreme dynamic range (`10^{-8}..10^{8}` in `stress_0`) broke naive additive water-level checks (`lo - 1e-11 <= cand`) and `baseline.Dinic`'s mismatched `1e-12`/`1e-9` tolerances; replacing them with relative water-level checks + bisection fallback and `ExactDinic` (`1e-14`/`1e-15`) yielded `0` errors across all `576` static cases for `Murhekar_BRBI3n`, `B1_AdaptCap_ER`, `B2_WeakSplit_ER`, `B3_2A_certified`, and `B3_2A_ER_warm`.

---

## 4. Empirical Results Across `576` Static + `6` Sub-3 Gadgets + `500` Evo + `250` Iter-Max Evo

### 4.1 Targeted Sub-3 Gadget Matrix

| Algorithm | `Diag_B3a_M2000` | `Diag_B3a_M131072` | `Diag_ExactER_GK_r40` | `CE_B1_escape61_r30` | `CE_B1_band40_r30` | `CE_BFS2_stress` |
|---|---:|---:|---:|---:|---:|---:|
| `Qin_baseline` | `1.0000` | `1.0001` | `2.8203` | `2.7926` | `1.0003` | `1.1182` |
| `Murhekar_2611` | `1.0013` | `1.0000` | `1.5337` | `2.7926` | `1.7741` | `1.2816` |
| `B1_AdaptCap_ER` | `1.0013` | `1.0000` | `1.0667` | `1.2048` | `1.0500` | `1.1208` |
| `B2_WeakSplit_ER` | `1.0013` | `1.0000` | `1.5337` | `1.0574` | `1.7741` | `1.2816` |
| `2A_w_bkv(1.25)` | `1.2492` | **`12.3229`** | `1.0000` | `1.0000` | `1.0000` | `1.2475` |
| `B3_2A_certified(1.25)` | `1.2492` | `SKIP(>65k)` | `1.0000` | `1.0000` | `1.0000` | `1.2475` |
| **`B3_2A_ER_warm(1.25)`** | **`1.0013`** | **`1.0000`** (`54.6s`) | **`1.3077`** | **`1.0000`** | **`1.2500`** | **`1.1208`** |

### 4.2 Full `576` Static Adversarial Suite + `500` Evolutionary Steps

| Algorithm | Static Worst | Worst Static Case | Zero (`70`) | Err | Uncert | `>=2.5` | `>=2.8` | `>=3.0` | Evo (`500`) | Overall Worst |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Murhekar_2611` | `inf` (`3.2840` fin) | `stress_2_38` / `rand_fam2_62` | `3.0000` | `2` | `0` | `80` | `44` | `22` | `3.3451` | **`inf`** |
| `Murhekar_BRBI3n` | `3.2840` | `rand_fam2_62_n8_m31` | `2.4286` | `0` | `0` | `54` | `28` | `13` | `3.3451` | **`3.3451`** |
| `B1_AdaptCap_ER` | `3.2534` | `stress_1_185_n12_m42` | `1.6207` | `0` | `0` | `8` | `5` | `1` | `2.8276` | **`3.2534`** |
| `B2_WeakSplit_ER` | `3.2769` | `rand_fam2_25_n5_m16` | `2.2000` | `0` | `0` | `19` | `9` | `2` | `3.2693` | **`3.2769`** |
| **`B3_2A_certified(1.25)`** | **`2.2375`** | `stress_2_90_n11_m41` | **`1.6286`** | **`0`** | **`0`** | **`0`** | **`0`** | **`0`** | **`1.9984`** | **`2.2375`** |
| **`B3_2A_ER_warm(1.25)`** | **`2.2147`** | `rand_fam2_52_n4_m23` | **`1.9444`** | **`0`** | **`0`** | **`0`** | **`0`** | **`0`** | **`1.9918`** | **`2.2147`** |

### 4.3 Explicit Trap Matrix & Iteration-Max Evo

- **Explicit Traps (`B3_2A_ER_warm` vs `B3_2A_certified` vs `Murhekar_BRBI3n`)**:
  - `CE1_period2_cycle`: `Murhekar_BRBI3n = 3.0035`, `B3_2A_certified = 1.0000`, `B3_2A_ER_warm = 1.9758`
  - `CE4_tight_GK_r40`: `Murhekar_BRBI3n = 2.8203`, `B3_2A_certified = 1.0000`, `B3_2A_ER_warm = 1.0667`
  - `CE4b_4gk_tight_r40`: `Murhekar_BRBI3n = 2.8956`, `B3_2A_certified = 1.9345`, `B3_2A_ER_warm = 2.1213`
  - `Domino_9group_hard`: `Murhekar_BRBI3n = 2.7147`, `B3_2A_certified = 1.0720`, `B3_2A_ER_warm = 1.1332`
  - `Table1_r12`: `Murhekar_BRBI3n = 2.6724`, `B3_2A_certified = 1.8688`, `B3_2A_ER_warm = 1.8688`
- **250-Step Iteration-Maximizing Evolutionary Stress (`n=5, m=16`)**: `best_iters = 46` (`tr = 19, wj = 26, bfs2 = 0`), `worst_efx_seen = 1.9430`, `uncertified = 0`.
- **Empirical Refutation of (B1) & (B2)**: Even with `BRBI(m <= 3n)`, `B1_AdaptCap_ER` still hits `3.2534` (`stress_1_185_n12_m42`) and `B2_WeakSplit_ER` hits `3.2769` (`rand_fam2_25_n5_m16`), confirming neither adaptive heuristic gives a `< 3` guarantee.

---

## 5. Honest Lemma-by-Lemma Audit (`PROVED < 3` vs `EXACT REMAINING GAP`)

### What IS 100% Mathematically Proved (Worst-Case Poly-Time)
1. **Sparse Regime ($m \le 3n$)**: `BRBI(k=1)` (Qin et al., App. B) returns a $\max\{1, \lceil (m-n)/n \rceil\} \le \mathbf{2}$-EFX allocation in $O(nm)$ time (**PROVED**).
2. **Exact $1$-MPB & Consecutive Weight-Jump Bound (Exact Arithmetic)**: Each transfer moves along tight edges in $G_1$; each weight jump scales $w_R$ by $\beta = \max_{i \in R, k \notin R, g \in X_k} \frac{p_g}{w_i c'_{ig}} < 1$, preserving $p_g = \min_i w_i c'_{ig}$ and adding $\ge 1$ agent to $R$. Hence at most $n-1$ consecutive jumps occur between transfers: $\#\text{jumps} \le (n-1)(T+1)$ (**PROVED**).
3. **Fixed-Weight `BFS 1` Phase**: Under exact non-degeneracy (`G_1` forest), `BFS 1` preserves $\rho' \ge \rho$, creates no new violators, and terminates in $O(n^3)$ steps per fixed-$(w,\rho)$ epoch (Mahara Lemma 3.8) (**PROVED**).
4. **Certified Conditional `< 3`-EFX Output**: Whenever `B3_2A_ER_warm` (or `B3_2A_certified`) reaches `viol_set = empty` with nonempty bundles, exact $1$-MPB on $c_{\text{nd}}$, and $\alpha$-pEF1 ($\alpha < 2$, e.g. $\alpha = 1.25$), normalized `gm_swap` completes in $\le n$ swaps with ratio $\le (1+\alpha)(1+10^{-7})(1+m\xi) < 3$ on both positive and zero-entry original instances (for $m\xi < 1/\lambda$ and $\lambda(1+m\xi) < 3$) (**PROVED**).

### The Exact Remaining Gap Blocking an Unconditional `< 3`-EFX Theorem
- **Primary Unresolved Complexity Lemma**: Proving a worst-case polynomial bound on **total transfer iterations $T$** across weight jumps (since weight jumps lower $\rho$ relative to $N \setminus R_{\text{all}}$, increasing normalized residuals of outsiders and creating new violators) and across `viol_set`-only `BFS 2` steps when $R_{\text{all}} = N$ (where non-violator interior nodes $r > a$ can gain price $p_{gn} - p_{gp} > 0$, potentially creating new violators or non-monotone bundle changes).
- **Secondary Bit-Complexity Requirement**: Replacing the heuristic $10^{-7}$ floating-point non-degeneracy perturbation and tolerance-based tight-edge checks with an exact polynomial-bit symbolic/rational perturbation + bit-length bound across weight jumps, or proving an independent polynomial-time $\alpha$-pEF1 ($\alpha < 2$) + $(1+\varepsilon)$-MPB oracle via another mechanism.
