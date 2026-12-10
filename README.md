# Exact EFX Allocations for 3 Agents and 9 Additive Chores (Plus Companion Studies)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean4/lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-Zero_Dependencies-brightgreen)](lean4/lakefile.toml)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](lean4/EFX/MainTheorem.lean)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25028352.svg)](https://doi.org/10.5281/zenodo.25028352)

> **Main Theorem.** Every additive chore division instance with $n = 3$ agents, $m = 9$ indivisible chores, and arbitrary nonnegative costs admits a complete exact EFX (envy-free up to any chore) allocation.

Combined with Kobayashi–Mahara–Sakamoto ($m \le 2n$, *TCS 2025* / *SAGT 2023*) and Xinkai Zhang ($n = 3, m \in \{7, 8\}$, [`arXiv:2609.10585`](https://arxiv.org/abs/2609.10585)), this repository provides an **independent**, Lean-4-formalized and dual-solver-verified proof of exact EFX existence for three agents and $m = 9$ additive chores.

This repository brings together:
1. **Paper**: [`paper/efx_3agents_9chores.pdf`](paper/efx_3agents_9chores.pdf) (11 pages; [`paper/efx_3agents_9chores.tex`](paper/efx_3agents_9chores.tex))
2. **Standalone Lean 4 Formalization**: [`lean4/`](lean4/) (2,687 lines, `leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, strictly standard axioms)
3. **Dual-Certified SMT Proof Tree & 7-Layer Audit**: `16,740` binary-tree leaves independently verified by both **Z3** and **cvc5 `--check-proofs`** in both `alt` and `zhang16` encodings (`443,538.39` total CPU seconds; audit passes in `417.05s`)
4. **Companion Computational Studies**: [`companion_studies/`](companion_studies/) covering `m = 9..12` exact counterexample search (`1,495,872` exact evaluations, `0` counterexamples), algebraic cubic chores lower bounds ($x^3 + 6x^2 - 6x - 2 = 0$, $\gamma_3 \approx 1.10083$), and `< 3`-EFX structural/algorithmic experiments.

---

## Prior and Concurrent Work (Independent Discovery)

This proof and its standalone Lean 4 formalization were developed independently from Kobayashi–Mahara–Sakamoto (2025) and Xinkai Zhang (`arXiv:2609.10585`), without prior knowledge of the October/December 2026 Zenodo and GitHub releases below. We make **no priority claim** on the existence of exact EFX allocations for $n = 3, m = 9$ additive chores, and thank Xinkai Zhang for pointing out these concurrent and prior works:

1. **Anonymous (Oct 8, 2026)**, *Nine chores for three agents*, Zenodo [`10.5281/zenodo.23234194`](https://doi.org/10.5281/zenodo.23234194) — resolves $n = 3, m = 9$ using strict-positivity perturbation, a row-minimum-lowering reduction ($21$ free variables), and a monolithic Z3 UNSAT refutation with standalone Python Farkas/RUP proof replay (no proof-assistant formalization).
2. **Heming Xiao (Dec 2026)**, *Exact EFX for three agents and four types of chores* ([`heming-xiao/exact-efx-four-types`](https://github.com/heming-xiao/exact-efx-four-types), Zenodo [`10.5281/zenodo.24766259`](https://doi.org/10.5281/zenodo.24766259)) and *Exact EFX for three agents and up to ten additive chores* ([`heming-xiao/exact-efx-ten-chores`](https://github.com/heming-xiao/exact-efx-ten-chores)) — push the frontier to four chore types and $m = 10$ with Lean 4 formalizations.

### Methodological Comparison with Zenodo `23234194` ($n = 3, m = 9$)

| Aspect | Zenodo `10.5281/zenodo.23234194` (Oct 2026) | This Repository (`chores-efx-3agent`) |
|---|---|---|
| **Shared foundation** | Shared-cheapest-chore insertion (KMS 2025 / Zhang 2026) + `QF_LRA` SMT refutation | Same shared-cheapest-chore insertion + `QF_LRA` SMT refutation |
| **Canonical domain** | Strict-positivity perturbation + **Minimum-Lowering Lemma** ($c_{00}=c_{11}=c_{22}=0$, $c_{01}=c_{10}=c_{20}=1$; **$21$ free real variables**; $18{,}150$ surjective clauses; $1{,}533$ empty-bundle cases proved separately) | **No perturbation & no minimum-lowering**: un-lowered **$27$-variable** `CanAlt` / `CanZhang` domain (row sum $= 1$, $c_{00} \le c_{11} \le c_{22}$, all $19{,}683$ allocations inside the formal model) |
| **Refutation architecture** | Single monolithic $21$-variable Z3 query (~592s / ~1,328s with trace capture) + standalone Python Farkas & Boolean RUP trace replay (`4,550` clauses, `370,780` arithmetic axioms, `172,146` RUP clauses) | Adaptive **$16{,}740$-leaf** binary split tree (`4,811` unique core allocations), independently verified by **two SMT solvers (`Z3` + `cvc5 --check-proofs`)** across **two canonical encodings (`alt` + `zhang16`)** and audited in `417.05s` |
| **Formalization & trust boundary** | Written reductions on paper + Python RUP/Farkas checker; **not formalized** in a proof assistant | **2,687 lines of standalone Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`, standard axioms only)** verifying all reductions, pruning soundness, split-tree soundness, dual-encoding equivalence, and rational Farkas checking; leaf UNSAT discharged by dual solvers |

---

## 1. Repository Layout

### Primary `n = 3, m = 9` Proof & Formalization
- **Paper**:
  - [`paper/efx_3agents_9chores.pdf`](paper/efx_3agents_9chores.pdf) — 11-page compiled manuscript
  - [`paper/efx_3agents_9chores.tex`](paper/efx_3agents_9chores.tex) & [`paper/refs.bib`](paper/refs.bib)
- **Lean 4 Library (`lean4/`, 2,687 lines, 0 `sorry`, `[propext, Classical.choice, Quot.sound]`)**:
  - [`lean4/lean-toolchain`](lean4/lean-toolchain): pinned to `leanprover/lean4:v4.36.0`
  - [`lean4/lakefile.toml`](lean4/lakefile.toml): pure `Init`, zero external packages
  - [`lean4/EFX.lean`](lean4/EFX.lean) (4 lines): root export module
  - [`lean4/EFX/Defs.lean`](lean4/EFX/Defs.lean) (536 lines): `ratSum`, `skipAt`/`unskipAt`, `ratSum_perm`, `IsEFX`, `AllEFX`, scaling & permutation invariances
  - [`lean4/EFX/Reductions.lean`](lean4/EFX/Reductions.lean) (1,581 lines): `efx_of_zero_row`, `efx_acyclic_envy`, 5-case `efx_insertion_shared_cheapest`, and full symmetry-breaking reduction `efx_of_canonical_alt`
  - [`lean4/EFX/Soundness.lean`](lean4/EFX/Soundness.lean) (532 lines): `badUnpruned_iff_badPruned`, `SplitTree`/`tree_sound`, `zhang16_implies_alt_rev`, and rational Farkas certificate verifier `farkas_unsat_sound`
  - [`lean4/EFX/MainTheorem.lean`](lean4/EFX/MainTheorem.lean) (34 lines): end-to-end conditional theorem `efx_3_9_from_verified_tree`
- **SMT Proof Certificates & Seven-Layer Audit**:
  - [`m9_full_dual_cvc5_verified.json.gz`](m9_full_dual_cvc5_verified.json.gz) (`3.8 MB` compressed; decompresses to `45 MB` JSON with all `16,740` leaves, `1,435,536` core clauses, `4,811` unique allocations)
  - [`m9_stage1_pruned.json.gz`](m9_stage1_pruned.json.gz) (`3.4 MB` compressed stage-1 pruned tree)
  - [`m9_audit_report.json`](m9_audit_report.json): independent 7-layer audit (`ALL_PASSED: true`, `417.05s` wall time)
  - [`m8_tree_verified.json`](m8_tree_verified.json): 25-leaf inductive base-case certificate for $m = 8$
  - [`m7_disjoint_alt.json`](m7_disjoint_alt.json), [`m7_disjoint_mus.json`](m7_disjoint_mus.json), [`m7_disjoint_core.smt2`](m7_disjoint_core.smt2), [`m7_farkas_cert.json`](m7_farkas_cert.json): $m = 7$ root certificates
  - [`audit_m9_proof.py`](audit_m9_proof.py), [`dist_verify_m9.py`](dist_verify_m9.py), [`efx_common.py`](efx_common.py), [`efx_oracle.cpp`](efx_oracle.cpp), and helper search/audit scripts

### Companion Studies ([`companion_studies/`](companion_studies/))
Explicitly separated from the formally proved $m = 9$ theorem:
- [`companion_studies/lower_bounds/`](companion_studies/lower_bounds/) ([report](companion_studies/lower_bounds/TRACK3_VERDICT.md), [`efx_solver.hpp`](companion_studies/lower_bounds/efx_solver.hpp), [`verify_track3.py`](companion_studies/lower_bounds/verify_track3.py)):
  - **3-agent $m \in \{9,10,11,12\}$ counterexample search**: `0` counterexamples found ($\alpha^* \le 1$) across `1,495,872` exact evaluations.
  - **Exact Qin et al. (`4x10`) verification**: $\alpha^* = \frac{10000001}{9069653} \approx 1.10257813$, LP-rigid across all `1,536` near-optimal allocations.
  - **Independent cubic lower-bound family**: $x^3 + 6x^2 - 6x - 2 = 0$ ($\gamma_3 \approx 1.10083043$) realized at `6x14` ($\frac{605913}{550415}$) and `5x12` ($\frac{5067381}{4603345}$).
- [`companion_studies/sub3_approximation/`](companion_studies/sub3_approximation/) ([report](companion_studies/sub3_approximation/TRACK_B_SUB3_VERDICT.md), [`verify_sub3.py`](companion_studies/sub3_approximation/verify_sub3.py), [`sub3_results.json`](companion_studies/sub3_approximation/sub3_results.json)):
  - Structural diagnosis of why `arXiv:2611.07468` and `arXiv:2611.21387` hit `3`-EFX, plus hybrid algorithm `B3_2A_ER_warm(1.25)` achieving `<= 2.2147`-EFX across `582` adversarial tests (termination transfer bound $T$ remains open).

---

## 2. Reproducing the Verification

### Build and Axiom-Check the Lean 4 Formalization
```bash
cd lean4
lake build
lake env lean --stdin << 'EOF'
import EFX.MainTheorem
#print axioms EFX.efx_3_9_from_verified_tree
EOF
```
Expected: `Build completed successfully (12 jobs)` with `0` errors / `0` warnings, and axioms strictly `[propext, Classical.choice, Quot.sound]`.

### Decompress and Re-Run the 7-Layer SMT Audit
```bash
gunzip -k m9_full_dual_cvc5_verified.json.gz
python3 audit_m9_proof.py
```

### Compile the Paper
```bash
cd paper
pdflatex efx_3agents_9chores.tex
bibtex efx_3agents_9chores
pdflatex efx_3agents_9chores.tex
pdflatex efx_3agents_9chores.tex
```

---

## 3. Primary Artifact SHA-256 Checksums

| File | SHA-256 Digest |
|---|---|
| `m9_full_dual_cvc5_verified.json.gz` | `658c6f5e4fbbdfb2027751d80fed952eec0f01b13262f1c9523a0c1bb71626af` |
| `m9_full_dual_cvc5_verified.json` (uncompressed) | `39548c9d0113704205692cf9f4752024caeb0b9534129c3c3362880055bcfea4` |
| `m9_stage1_pruned.json.gz` | `f1e5dc83c5880701a182df7cf2b19fd158d7cc6b300b97126922abc70cb7b0c0` |
| `m9_stage1_pruned.json` (uncompressed) | `9d189758c7bc2a75db782a1dac51da0a36a1497dbdd45791a98afe9142eb4978` |
| `m9_audit_report.json` | `8a4f3406ff9d5420b4248373564dd04247fed47d78228c8a02356c8c` |
| `m8_tree_verified.json` | `7f487477a9ae02ed8a03980808d8e6c956d0f886b83a3a0b8b33b6896a9980c7` |
| `m7_disjoint_alt.json` | `6719af0cfeaa000d4cbb44616050091cef2bf24a830ac67435cb8d6d088c1d58` |

---

## 4. Trust Boundary & AI-Assistance Transparency

- **Trust Boundary**: `EFX.efx_3_9_from_verified_tree` formally proves in Lean 4's kernel that `AllEFX 8 → (t : SplitTree 9) → TreeLeavesUnsat 9 t → AllEFX 9`. The base case (`m = 8`) and the `16,740` finite LP/QF\_LRA leaf refutations are verified externally by both `Z3` and `cvc5 --check-proofs` (`443,538.39` CPU seconds), because materializing raw Alethe proof traces across all `16,740` leaves exceeds `~75 GB`.
- **Transparency Note**: AI coding and reasoning agents assisted with proof search engineering, multi-node SMT orchestration, Lean 4 formalization, and manuscript preparation under human direction. None of the claims rely on unverified text generation: every result is independently checkable via `lake build`, `audit_m9_proof.py`, `verify_track3.py`, and `verify_sub3.py`.
