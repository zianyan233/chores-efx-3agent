# Track 3 Computational Verdict: Additive Chores EFX Lower Bounds & 3-Agent Counterexample Hunt

All lower-bound and 1-EFX existence claims below use **strictly positive integer chore costs** ($c_{i,g} \ge 1$, so $\text{EFX}_0 = \text{EFX}_+$) and are exhaustively verified with zero floating-point rounding by [verify_track3.py](verify_track3.py) using exact Python `fractions.Fraction` branch-and-bound.

---

## Executive Summary

1. **Target 3A (Additive Chores Lower Bound vs. Qin et al. $1.10257844$)**:
   - **Did not surpass $\gamma_{\text{Qin}} \approx 1.10257844$ ($2x^4 + 2x^3 - 2x^2 - 2x - 1 = 0$)** across extensive C++ multi-start SA, evolutionary, multi-type, cyclic/graph-symmetric, and asymmetric searches over $n \in \{4,5,6,7,8\}$ agents and $m \in \{9,\dots,18\}$ chores.
   - **Exact Reproduction & LP Rigidity of Qin et al. ($4 \times 10$)**: Reconstructed and verified Qin et al.'s `4x10` integer instance at exact $\alpha^* = \frac{10000001}{9069653} \approx 1.1025781251$ (`1378` nodes, `0.009s`), compressed down to small integer approximations ($\frac{11}{10}$ at $B=150$, $\frac{250}{227}$ at $B=500$, $\frac{1328}{1205}$ at $B=2000$), independently rediscovered cold-start (`1643078/1490471 = 1.10238844`), and confirmed via subgradient LP across all $1536$ full $40$-dimensional near-optimal allocations that `Qin 4x10` is an isolated local maximum (`max min violation margin = 0.00000000e+00`).
   - **Near-Tie 4-Agent Extensions**: Discovered `4x12_m31221111` ($\frac{2068355}{1876112} \approx 1.10246883$) and `4x11_m3122111` ($\frac{2624377}{2380516} \approx 1.10244040$).
   - **Independent New Algebraic Cubic Family ($x^3 + 6x^2 - 6x - 2 = 0$, $\gamma_3 \approx 1.10083043$)**: Independently discovered across both mirror-symmetric `6x14` (`3+3`, pure 4-value alphabet $\{B, b, a, 1\}$ yielding $\frac{605913}{550415} \approx 1.10082937$ and small clean $\frac{688}{625} = 1.1008$, $\frac{11}{10} = 1.1$) and asymmetric `5x12` (`3+2`, yielding $\frac{5067381}{4603345} \approx 1.10080409$ and small integer $\frac{11}{10}$), with a complete pigeonhole case-exclusion proof below.
   - **Higher Agent Counts ($n=7$)**: Found `7x16` (`5+2`) hitting $\frac{436027}{410329} \approx 1.06262779$.

2. **Target 3B (3-Agent Exact Chores EFX Counterexample Search, $m \in \{9,10,11,12\}$)**:
   - **Result: ZERO counterexamples found ($\alpha^* \le 1$) across $1{,}495{,}872$ exact evaluations** spanning general (`log`, `sorted_norm`, `extreme`, `zero_efx+`, `zero_efx0`), Identical-Ordering (`IDO_log`, `IDO_3val`, `IDO_exp`, `Gen_3val`, `Gen_extreme`), and targeted asymmetric perturbation attacks on the tightest instances (`min_1EFX_count = 1..3`).
   - On the hardest IDO instances where canonical exact `1-EFX` allocations shrink to **just 1 or 2 solutions** (`m=10` and `m=12` each have `min_1EFX_count = 1`), `verify_track3.py` explicitly verifies `1-EFX` witnesses with `opt_alpha = 1/1`.

---

## Solver Engineering & Differential Correctness

The C++ solver engine ([efx_solver.hpp](efx_solver.hpp)) implements `ExactSolver::solve`:
- Groups identical agent rows and identical chore columns into multiplicities, assigning columns in non-decreasing lexicographic order across tied symmetric agents while enforcing $\max_{i \neq j} \frac{c_i(S_i) - \min_{g \in S_i} c_i(g)}{c_i(S_j)} < \text{cutoff}$ via exact integer cross-multiplication and suffix cost lower bounds (`can_prune`).
- Differential validation passed **1,010 random `n=3,4` tests** against brute-force enumeration and **200 `n=5,6` cross-checks**, plus AddressSanitizer / UndefinedBehaviorSanitizer checks (`check_ub.cpp`).
- Final Python verification ([verify_track3.py](verify_track3.py)) runs completely independent exact `fractions.Fraction` branch-and-bound and re-evaluates `efx_ratio_exact(C, witness)` from scratch.

---

## Target 3A: Exact Verified Instances

### Summary Table (All Verified by `python3 verify_track3.py`, exit code `0`)

| Instance | Size (`n x m`) | Structure / Mults | Exact `opt_alpha` | Decimal | B&B Nodes | Python Time |
| :--- | :--- | :--- | :--- | :--- | ---: | ---: |
| `Qin_et_al_4x10` | `4x10` | `2+2`, `[3,1,2,2,1,1]` | `10000001/9069653` | `1.102578125095` | `1378` | `0.009s` |
| `Qin_compressed_2000` | `4x10` | `2+2`, `[3,1,2,2,1,1]` | `1328/1205` | `1.102074688797` | `1410` | `0.008s` |
| `Qin_compressed_500` | `4x10` | `2+2`, `[3,1,2,2,1,1]` | `250/227` | `1.101321585903` | `1414` | `0.008s` |
| `Qin_compressed_150` | `4x10` | `2+2`, `[3,1,2,2,1,1]` | `11/10` | `1.100000000000` | `1344` | `0.007s` |
| `ColdStart_4x10_sm24` | `4x10` | `2+2`, `[2,2,1,1,3,1]` | `1643078/1490471` | `1.102388439627` | `1516` | `0.012s` |
| `4x12_m31221111` | `4x12` | `2+2`, `[2,2,1,1,1,1,3,1]` | `2068355/1876112` | `1.102468829153` | `1543` | `0.007s` |
| `4x11_m3122111` | `4x11` | `2+2`, `[2,2,1,1,3,1,1]` | `2624377/2380516` | `1.102440395276` | `1487` | `0.004s` |
| `6x14_cubic_1000000` | `6x14` | `3+3`, `[5,1,3,3,1,1]` | `605913/550415` | `1.100829374199` | `17107` | `0.126s` |
| `6x14_cubic_10000` | `6x14` | `3+3`, `[5,1,3,3,1,1]` | `688/625` | `1.100800000000` | `17074` | `0.125s` |
| `6x14_cubic_400` | `6x14` | `3+3`, `[5,1,3,3,1,1]` | `11/10` | `1.100000000000` | `16241` | `0.130s` |
| `6x14_free_m513311` | `6x14` | `3+3`, `[3,3,1,1,5,1]` | `3744436/3402025` | `1.100649172184` | `17661` | `0.120s` |
| `5x12_43311_best` | `5x12` | `3+2`, `[4,3,3,1,1]` | `5067381/4603345` | `1.100804089200` | `10006` | `0.156s` |
| `5x12_cubic_500` | `5x12` | `3+2`, `[4,3,3,1,1]` | `11/10` | `1.100000000000` | `10933` | `0.135s` |
| `5x12_4122111_free` | `5x12` | `3+2`, `[4,1,2,2,1,1,1]` | `920275/840909` | `1.094381199393` | `6980` | `0.038s` |
| `7x16_5+2_64321` | `7x16` | `5+2`, `[6,4,3,2,1]` | `436027/410329` | `1.062627793795` | `63667` | `1.648s` |

Additional C++ hits below `1.09` / `1.05` in multi-type and extended templates (verified via [efx_solver.hpp](efx_solver.hpp)):
- `4x10` multi-type (`2+1+1` and `4`-type with shared `3*(B,B,B,B)+1*(c,c,c,c)` core): `26/25 = 1.04` (`2+1+1`), `29/28 = 1.0357142857` (`4`-type); `5x12` (`2+2+1`): `1601/1600 = 1.000625` ([hunt_shared_core_4type.cpp](hunt_shared_core_4type.cpp), `59.64s`).
- `4x10_2+2_m322111` (cold-start in [hunt_shatter_v4.cpp](hunt_shatter_v4.cpp), `173.76s`): `19570637/17754063 = 1.1023187763`; `4x11_2+2_332111`: `4903283/4517771 = 1.0853323464`; `K_4`/`K_5` cyclic/graph symmetries ([hunt_graph_symmetry.cpp](hunt_graph_symmetry.cpp)) remained `< 1` (best `190965/190967`).

---

### Exact Integer Cost Matrices & Tight Witnesses (Target 3A)

Notation: `exp_2type(n0, n1, mults, r0, r1)` denotes `n0` rows of Type 0 and `n1` rows of Type 1, where group `k` is repeated `mults[k]` times with Type-0 cost `r0[k]` and Type-1 cost `r1[k]`.

1. **`Qin_et_al_4x10`** (`2+2`, `mults = [3, 1, 2, 2, 1, 1]`):
   - `T0 = [10000001, 6269720, 7018082, 1025785, 1, 7018082]`
   - `T1 = [10000001, 6269720, 1025785, 7018082, 7018082, 1]`
   - `opt_alpha = 10000001/9069653 = 1.102578125095`, witness `[1, 3, 3, 0, 2, 2, 0, 2, 0, 2]`: Agent 3 (`[1, 2]`, two `10000001` chores) envies Agent 2 (`[4, 5, 7, 9]`, costs `1025785 + 1025785 + 7018082 + 1 = 9069653`) at `10000001/9069653`.
   - LP rigidity audit: across all `168` tight `4x6` (`44` canonical $\le 1.16$) and `1536` expanded `4x10` allocations, subgradient LP max min-violation margin = `0.00000000e+00`.

2. **`Qin_compressed_150` / `500` / `2000`** (`2+2`, `mults = [3, 1, 2, 2, 1, 1]`):
   - `150`: `T0 = [150, 94, 105, 15, 1, 105]`, `T1 = [150, 94, 15, 105, 105, 1]` $\to$ **`11/10 = 1.1`**, witness `[1, 2, 3, 3, 2, 2, 0, 0, 0, 0]` (`1344` nodes).
   - `500`: `T0 = [500, 313, 351, 51, 1, 351]`, `T1 = [500, 313, 51, 351, 351, 1]` $\to$ **`250/227 = 1.1013215859`**, witness `[1, 3, 3, 0, 2, 2, 0, 2, 0, 2]`.
   - `2000`: `T0 = [2000, 1253, 1403, 205, 1, 1403]`, `T1 = [2000, 1253, 205, 1403, 1403, 1]` $\to$ **`1328/1205 = 1.1020746888`**, witness `[1, 2, 3, 0, 2, 3, 1, 1, 0, 0]`.

3. **`ColdStart_4x10_sm24`** (`2+2`, `mults = [2, 2, 1, 1, 3, 1]`):
   - `T0 = [1068249, 7325807, 1, 7326030, 10433297, 6539649]`
   - `T1 = [7325807, 1068249, 7326030, 1, 10433297, 6539649]`
   - `opt_alpha = 1643078/1490471 = 1.1023884396`, witness `[0, 0, 2, 2, 0, 0, 1, 2, 3, 3]`.

4. **`4x12_m31221111`** (`2+2`, `mults = [2, 2, 1, 1, 1, 1, 3, 1]`):
   - `T0 = [384486, 2633715, 1, 1, 2632820, 1, 3752224, 2351808]`
   - `T1 = [2633715, 384486, 1, 1, 1, 2632820, 3752224, 2351808]`
   - `opt_alpha = 2068355/1876112 = 1.1024688292`, witness `[0, 0, 2, 2, 0, 0, 0, 0, 1, 2, 3, 3]`: Agent 2 (`[2, 3, 9]`, `384486 + 384486 + 3752224`) envies Agent 1 (`[8]`, `3752224`) by `4136710/3752224 = 2068355/1876112`.

5. **`4x11_m3122111`** (`2+2`, `mults = [2, 2, 1, 1, 3, 1, 1]`):
   - `T0 = [3342877, 487722, 3342021, 1, 4761032, 1, 2982172]`
   - `T1 = [487722, 3342877, 1, 3342021, 4761032, 1, 2982172]`
   - `opt_alpha = 2624377/2380516 = 1.1024403953`, witness `[2, 2, 0, 0, 0, 0, 1, 2, 3, 0, 3]`.

6. **`6x14_cubic_1000000` / `10000` / `400`** (`3+3` mirror-symmetric 4-value alphabet, `mults = [5, 1, 3, 3, 1, 1]`):
   - `B, b, a, e`: `5*(B,B), 1*(b,b), 3*(b,a), 3*(a,b), 1*(e,b), 1*(b,e)`.
   - `(1000000, 605913, 100830, 1)` $\to$ `605913/550415 = 1.1008293742`, witness `[1, 2, 3, 4, 5, 0, 4, 5, 5, 1, 2, 3, 0, 0]`: Agent 0 (`[5, 12, 13]`, costs `[605913, 1, 605913]`, `rem=1211826`) envies Agents 1, 2, 3 (each costing `1000000 + 100830 = 1100830` to Type 0, e.g., Agent 3 holds `[2, 11]` = `(B,B)+(a,b)` costing `1000000+100830` to Type 0 and `1000000+605913` to Type 1) at `1211826/1100830 = 605913/550415`.
   - `(10000, 6059, 1008, 1)` $\to$ **`688/625 = 1.1008`**, witness `[2, 3, 4, 5, 5, 4, 1, 3, 3, 0, 1, 1, 0, 0]` (`Agent 3` envies `Agent 2` at `11008/10000`).
   - `(400, 242, 40, 1)` $\to$ **`11/10 = 1.1`**.

7. **`6x14_free_m513311`** (`3+3`, `mults = [3, 3, 1, 1, 5, 1]`):
   - `T0 = [1027233, 6187573, 6186839, 1, 10206075, 6188287]`
   - `T1 = [6187573, 1027233, 1, 6186839, 10206075, 6188287]`
   - `opt_alpha = 3744436/3402025 = 1.1006491722`, witness `[0, 1, 1, 1, 3, 3, 0, 0, 2, 3, 4, 5, 5, 4]`.

8. **`5x12_43311_best` & `5x12_cubic_500`** (`3+2`, `mults = [4, 3, 3, 1, 1]`):
   - `5x12_43311_best`: `T0 = [4603345, 2789559, 464036, 2789313, 1]`, `T1 = [863863, 101206, 1450900, 375897, 5045300]`; `opt_alpha = 5067381/4603345 = 1.1008040892`, witness `[0, 1, 2, 4, 3, 3, 3, 1, 1, 2, 3, 2]` (Agents 1 and 2 have `rem = 5067381 = B + a` and envy Agents 0 (`4603345`) and 4 (`[3]`, `4603345`)).
   - `5x12_cubic_500`: `T0 = [500, 50, 303, 1, 302]`, `T1 = [9, 15, 1, 4100, 4]` $\to$ **`11/10 = 1.1`**, witness `[1, 2, 3, 4, 0, 1, 2, 0, 3, 4, 2, 0]`.

9. **`5x12_4122111_free`** (`3+2`, `mults = [4, 1, 2, 2, 1, 1, 1]`):
   - `T0 = [5045454, 476196, 3181322, 476353, 2862690, 1, 7741481]`
   - `T1 = [41953, 186770, 4035, 72121, 15775, 72171, 2989]`
   - `opt_alpha = 920275/840909 = 1.0943811994`, witness `[0, 1, 2, 3, 2, 4, 4, 0, 1, 4, 2, 4]`.

10. **`7x16_5+2_64321`** (`5+2`, `mults = [6, 4, 3, 2, 1]`):
    - `T0 = [3475043, 217918, 1962665, 217824, 1961578]`
    - `T1 = [33526, 67755, 5033, 262556, 14830]`
    - `opt_alpha = 436027/410329 = 1.0626277938`, witness `[1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 0, 5, 6, 4, 4, 0]`.

---

## Algebraic Proof of the New `6x14` Cubic Lower-Bound Family ($x^3 + 6x^2 - 6x - 2 = 0$)

### Theorem (6 Agents, 14 Chores, 2 Agent Types, 4 Cost Values)
Consider `3` Type-0 agents $\{0,1,2\}$ and `3` Type-1 agents $\{3,4,5\}$, and `14` chores grouped as:
$$5\times(B,B),\quad 1\times(b,b),\quad 3\times(b,a),\quad 3\times(a,b),\quad 1\times(e,b),\quad 1\times(b,e)$$
with $(B, b, a, e) = (1000000, 605913, 100830, 1)$. No allocation achieves EFX ratio $< \frac{605913}{550415} \approx 1.1008293742$.

In the scale limit $B=1, e \to 0^+$, setting $a = \gamma_3 - 1$ and $b = \gamma_3^2/2$ where $\gamma_3 \approx 1.1008304326847451$ is the unique positive root of
$$x^3 + 6x^2 - 6x - 2 = 0,$$
every tight bottleneck equals $\gamma_3$:
$$\frac{2b}{B+a} = \gamma_3,\qquad \frac{B+a}{B} = \gamma_3,\qquad \frac{B}{b+3a} = \frac{1}{\frac{\gamma_3^2}{2} + 3\gamma_3 - 3} = \gamma_3.$$

### Human-Readable Case-Exclusion Proof (verified over all $B$-partitions `< 3/2` in `0.08s`)
Let $(S_0,\dots,S_5)$ be any allocation with $\alpha$-EFX ratio $< \frac{605913}{550415}$.
1. **No empty bundles**: Since $m=14 > 6$, some agent holds $\ge 2$ chores; any empty bundle forces infinite EFX ratio.
2. **Pigeonhole on the 5 $(B,B)$ chores**: Let $k_i$ be the number of $(B,B)$ chores held by agent $i$. In any type $t \in \{0,1\}$, the total cost of all $9$ non-$B$ chores is $5b + 3a + e = 3332056$ (specifically, 5 chores of value $b$, 3 of value $a$, and 1 of value $e$).
   - **If some agent holds $\ge 3$ $B$-chores** (e.g. `(0,0,0,1,1,3)`, `(0,0,0,0,1,4)`, `(0,0,0,0,0,5)`): that agent's $\text{rem} \ge 2B$, while at least $3$ agents get $0$ $B$-chores. At least one zero-$B$ agent has Type-$t$ cost $\le \lfloor (5b+3a+e)/3 \rfloor = 1110685$, giving ratio $\ge 2000000 / 1110685 > 1.80$.
   - **If $\ge 4$ agents get $0$ $B$-chores** (including `(0,0,0,0,2,3)`): some agent holds $\ge 2B$ ($\text{rem} \ge B$), while one of the $\ge 4$ zero-$B$ agents has cost $\le \lfloor 3332056 / 4 \rfloor = 833014$, giving ratio $\ge 1000000 / 833014 > 1.20$.
3. **Only three partitions of the five $(B,B)$ chores remain** (confirmed exhaustively for `< 3/2`, where every other partition has $\alpha \ge 1.5$):
   - **Case `(0, 0, 0, 1, 2, 2)`**: Two agents hold $\ge 2B$ ($\text{rem} \ge B$). Fix the type $t$ of a $2B$-holder. All three $0B$-agents must have Type-$t$ cost $> B / (605913/550415) \approx 908404$. Yet Type $t$ only has **5** chores of value $b$ (`1*(b,b) + 3 + 1`). By pigeonhole across the $3$ $0B$-agents, at least one $0B$-agent gets $\le 1$ chore of Type-$t$ value $b$, so even taking all three $a$'s and $e$, its Type-$t$ cost is at most $b + 3a + e = 605913 + 3(100830) + 1 = 908404$. Thus $\alpha \ge \frac{1000000}{908404} = \frac{250000}{227101} \approx 1.10083179$.
   - **Case `(0, 0, 1, 1, 1, 2)`**: One agent holds $2B$ ($\text{rem} \ge B$, say Type $t$), three agents hold $1B$, and two agents $j_1, j_2$ hold $0B$. Both $j_1, j_2$ need Type-$t$ cost $\ge 908405$.
     - Exhaustive column-type enumeration over this partition proves the tightest feasible allocation is `T0=(0,0,1), T1=(1,1,2)` with $\alpha = \frac{110083}{100000} = 1.100830 > \frac{605913}{550415}$ (next level $\frac{250000}{227101}$): any configuration supplying $\ge b+3a+e$ to one $0B$-agent and $\ge 2b$ (without creating `2b/((B+a))` or `(2b+...)->rem >= 2b >= 1.21B`) to the other $0B$-agent leaves at least one $1B$-agent holding $\{B, x, y\}$ (with $x,y \ge a$) envying a solo $\{B\}$ agent at $(B+a)/B = 1100830/1000000 = 1.100830$.
   - **Case `(0, 1, 1, 1, 1, 1)`**: Five agents hold $1B$ and one agent $j_0$ (say Type $0$ by symmetry) holds $0B$.
     - Because there are $9$ non-$B$ chores (`5*b, 3*a, 1*e` for Type 0; `5*b, 3*a, 1*e` for Type 1), if any $1B$-agent is solo $\{B\}$ then no $1B$-agent can hold $\{B, x, y\}$ with $\max(x,y) \ge a$ without creating $(B+a)/B = 1.100830 > \frac{605913}{550415}$.
     - If any $1B$-agent holds $\ge 2$ small chores including any $b$-chore ($\{B, b, x\}$), its $\text{rem} \ge B + b = 1605913$; yet not all $5$ $1B$-agents can absorb $b$ or $a$ symmetrically (there are only $3$ copies of $(a,b)$ and $3$ of $(b,a)$), forcing ratio $\ge (B+b)/(B+a) > 1.45$ or $\frac{B}{b+3a+e}$.
     - Otherwise, $j_0$ must take at least $2$ chores of Type-0 cost $b$ plus a third small chore (e.g., `(b,b)+(e,b)+(b,e)` giving $\text{rem} = 2b = 1211826$), envying a $1B$-agent holding $(B,B)+(a,b)$ (Type-0 cost $B+a = 1100830$), which enforces exact ratio $\frac{2b}{B+a} = \frac{1211826}{1100830} = \frac{605913}{550415}$. $\blacksquare$

---

## Target 3B: 3-Agent Exact EFX Counterexample Search ($m \in \{9, 10, 11, 12\}$)

Across **3 independent C++ exact branch-and-bound sweeps totaling $1{,}495{,}872$ exact evaluations** (`opt_alpha > 1.0` strictly forbidden by stopping/reporting immediately if hit), **no counterexample was found**:

1. **[hunt_3agent.cpp](hunt_3agent.cpp)**: `1,114,752` exact evaluations over $m \in \{9,10,11,12\}$ and 5 distributions (`log`, `sorted_norm`, `extreme`, `zero_efx+`, `zero_efx0`).
   - Best observed `opt_alpha`: `6766/6771 = 0.999262` (`m=9`), `5215/5218 = 0.999425` (`m=11`), `3656/3659 = 0.999180` (`m=12`). Minimum `1-EFX` canonical witness count seen: `4`.
2. **[hunt_3agent_ido.cpp](hunt_3agent_ido.cpp)** (`11.168410s`): `300,800` exact evaluations targeting Identical-Ordering (`IDO_log`, `IDO_3val`, `IDO_exp`) plus general `Gen_3val`/`Gen_extreme` (`90,200` on `m=9`, `90,200` on `m=10`, `60,200` on `m=11`, `60,200` on `m=12`).
   - **Zero counterexamples (`best_opt <= 1/1`)**. Found the tightest `min_1EFX_count` IDO bottlenecks (`min_count = 1` for `m=10, 12`; `2` for `m=9`; `3` for `m=11`).
3. **[attack_3agent_unique.cpp](attack_3agent_unique.cpp)**: `80,320` exact evaluations (80 asymmetric restarts $\times$ 250 SA steps per seed) starting from all 4 unique/near-unique `1-EFX` seeds.
   - `any_ce = NO` (`best_alpha`: `m=9 -> 794421/796595 (0.997271)`, `m=10 -> 450006/453203 (0.992946)`, `m=11 -> 216488/216947 (0.997884)`, `m=12 -> 860669/861776 (0.998715)`).

### Verified Tightest 3-Agent IDO Instances (`verify_track3.py`)

| Instance | Size | Verified Exact `opt_alpha` | Nodes | Verified `1-EFX` Allocation Witness |
| :--- | :--- | :--- | ---: | :--- |
| `3x9_min2_IDO` (`min_1EFX=2`) | `3x9` | `1/1 = 1.000000000000` | `36` | `[0, 1, 2, 0, 1, 2, 2, 2, 2]` |
| `3x10_min1_IDO` (`min_1EFX=1`) | `3x10` | `1/1 = 1.000000000000` | `11` | `[0, 1, 2, 0, 1, 2, 0, 1, 2, 0]` |
| `3x11_min3_IDO` (`min_1EFX=3`) | `3x11` | `1/1 = 1.000000000000` | `76` | `[0, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2]` |
| `3x12_min1_IDO` (`min_1EFX=1`) | `3x12` | `1/1 = 1.000000000000` | `21` | `[0, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 2]` |

Exact matrices (verified in [verify_track3.py](verify_track3.py)):
- `3x9_min2_IDO`: `[[1000000]*3 + [543049]*2 + [811]*4] * 3`
- `3x10_min1_IDO`: `[[1000000]*3 + [255011]*3 + [156]*4] * 3`
- `3x11_min3_IDO`:
  - `A0 = [1000000]*5 + [332024]*2 + [311996, 266, 266, 266]`
  - `A1 = [1000000]*5 + [332024]*2 + [346, 266, 266, 266]`
  - `A2 = [1000000]*5 + [332024]*3 + [313, 266, 266]`
- `3x12_min1_IDO`: `[[1000000]*5 + [183209]*3 + [455]*4] * 3`

---

## Reproducibility

```bash
python3 verify_track3.py
```
Outputs `ALL TARGET 3A AND TARGET 3B EXACT FRACTION ASSERTIONS PASSED!` (`0` errors, total runtime `< 2.5s`).
