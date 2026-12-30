# Lean 4 Proof Compression Audit Report (`arxiv/2610.35990` — Phase 2 Complete)

> Target: **Hongshen Chua, *Quadratic Reciprocity via Vandermonde Matrix*** (`arXiv:2610.35990v1`, *The American Mathematical Monthly*, 133(4), 2026), formalized in [`google-deepmind/formal-papers-2026`](https://github.com/google-deepmind/formal-papers-2026) @ `f9d1bd914e884d4f49573abc7aa3f2ba82fec413` (`leanprover/lean4:v4.36.0`).

## 1. Executive KPI Summary

| Metric | Value |
|---|---|
| **Total Declarations Audited** | **37** (27 non-trivial tactic proofs, 10 trivial 1-line term/`rfl` lemmas; **0 added helper lemmas**) |
| **Successfully Compressed Declarations** | **22 / 37** (**21 / 27** non-trivial proofs = **77.8%**) |
| **Proof-Body Lines (Non-Comment, ≤100 chars/line)** | 772 → **529** (**−243 lines, −31.48%**; max line = 100 chars) |
| **Proof-Body Lean Lexical Tokens (Net, incl. 0 helpers)** | 9,000 → **6,384** (**−2,616 tokens, −29.07%**) |
| **Full-Declaration Lines / Tokens** | 834 → 593 lines (−28.90%) / 11,009 → 8,393 tok (−23.76%) |
| **Total Heartbeats Change (All 37 Decls, Median-of-3)** | 109,103,377 → **74,406,357** (**-31.80%** — **34.70M fewer heartbeats!**) |
| **Mean / P95 Heartbeats Delta (All 37 Decls)** | **-9.49% / +7.96%** (Hard gate: ≤ +10.0%) |
| **Mean / P95 / Max Heartbeats Delta (22 Compressed Decls)** | **-15.96% / +8.92% / +9.56%** (Strict Pareto gate: ≤ +10.0%) |
| **Compute Budget (Phase 1 L4 + Phase 2 Zero-GPU CPU)** | Phase 1 L4 GPU: **140.5 min** (~2.37 hrs ≤ 3.0 hr cap); Phase 2 CPU-only (`VARIANT_CPU`, **0.0 GPU min**): **17.2 min** (≤ 90 min cap) |
| **Persistent Lean 4.36.0 Pool Throughput** | **6,357** total verified checks across Stages 0–4 (Phase 1 GPU batch avg 6.95 checks/s, peak **135.3 checks/s**; combined Stage 0–2 avg 5.89 checks/s) |
| **Engine v2 Unit Tests (`tests/test_metrics.py`)** | **Ran 9 tests in 0.002s — OK** |
| **Independent End-to-End Audit (`verify_submission.sh`)** | **PASS** (`axioms-used: ["propext","Classical.choice","Quot.sound"]`, 0 warnings, 0 `sorry`, 100% byte-identical headers) |

## 2. Four-Tier Compression Contribution Ledger (Stage 0 → Stage 1–3 → Stage 4)

Every stage below is evaluated cumulatively on the same 37 declarations with **0 added private helper lemmas** (`helper_lines = 0`, `helper_tokens = 0`, verified via `metrics.compute_net_accounting`), so whole-paper net reductions are 100% genuine:

| Pipeline Tier | Compute Used | Proof Lines (Δ) | Proof Tokens (Δ) | Share of Token Savings | Total Heartbeats (Δ vs Prev) |
|---|---|---:|---:|---:|---:|
| **Upstream Baseline** | — | 772 | 9,000 | — | 109,103,377 |
| **Stage 0: Zero-GPU Deterministic** | CPU High-Mem (391.9s, 0 GPU) | 745 (**−27**) | 8,642 (**−358**) | **13.7%** | 108,762,784 (-0.31%) |
| **Stage 1–3: L4 14B Neural + Subgoal Feedback + Style Wrap** | Colab Pro L4 (140.5 min) | 695 (**−50**) | 8,308 (**−334**) | **12.8%** | 109,945,090 (+1.08%) |
| **Stage 4: Flagship Structural Refactoring (Top-6)** | Colab CPU-Only (**0 GPU**, 17.2 min) | **529** (**−166**) | **6,384** (**−1,924**) | **73.5%** | **74,406,357** (**-32.57%**) |
| **Net Cumulative Total (0 Helper Lemmas Added)** | 2.37h L4 + CPU verify | **−243 lines (−31.48%)** | **−2,616 tokens (−29.07%)** | **100.0%** | **-34,697,020 HB (-31.80%)** |

### Final Winning-Stage Attribution Across All 37 Declarations

| Final Winning Stage | Declarations Won | Net Proof Tokens Saved | Net Proof Lines Saved | Share of Token Savings |
|---|---:|---:|---:|---:|
| `stage4_flagship_refactor` | 6 | 2,009 | 176 | 76.8% |
| `stage2_subgoal_fb` | 1 | 271 | 15 | 10.4% |
| `stage1_whole` | 7 | 137 | 15 | 5.2% |
| `stage1_subgoal` | 2 | 85 | 16 | 3.2% |
| `stage1_qwen3_subgoal` | 2 | 73 | 14 | 2.8% |
| `stage0` | 3 | 28 | 3 | 1.1% |
| `stage1_qwen3_whole` | 1 | 13 | 4 | 0.5% |
| `baseline` | 15 | 0 | 0 | 0.0% |

## 3. Stage 4 Top-6 Structural Refactoring & Readability Review

| Theorem | Module | Base L/Tok | Phase 1 L/Tok | Phase 2 (Stage 4) L/Tok | Total Tok Δ% | HB Δ% (vs Base) | Mathematical Refactoring Strategy |
|---|---|---:|---:|---:|---:|---:|---|
| `legendreSym_congr_detV_pow` | `QuadraticReciprocity` | 78/1026 | 75/1005 | **39/561** | **-45.3%** | **-12.6%** | Introduce local algebraic shorthands (`d`, `s`, `lhs`), factor `(s - d^{q-1}) c = (s d - d^q) d`, and apply Bézout linear combination directly |
| `sign_antiDiagReflect` | `Vandermonde` | 73/770 | 70/749 | **14/135** | **-82.5%** | **-77.7%** | Involution theorem `Equiv.Perm.sign_of_pow_two_eq_one` + unique fixed point `{0}` for odd $p$ (replaces 73-line double-product inversion count with exact docstring argument) |
| `int_cast_mem_ideal_span_iff_dvd` | `QuadraticReciprocity` | 58/690 | 57/672 | **32/383** | **-44.5%** | **-33.5%** | Use `Polynomial.cyclotomic_eq_minpoly` + `minpoly.isIntegrallyClosed_dvd` directly over $\mathbb{Z}$ (eliminating $\mathbb{Q}$ Gauss-lemma detour and separate $q = 0$ case) |
| `det_vandermondeRoots_sq` | `Vandermonde` | 48/439 | 45/432 | **26/248** | **-43.5%** | **-34.7%** | Collapse matrix-entry equivalence with `if_congr` and replace 10-line `calc` chain with 2-line `Matrix.det_permute` + `Matrix.det_diagonal` rewrite |
| `law_of_quadratic_reciprocity` | `QuadraticReciprocity` | 47/683 | 47/665 | **29/382** | **-44.1%** | **-76.5%** | Collapse congruence addition via `sub_add_sub_cancel`, then replace 24-way `nlinarith` split with triangle inequality `|a - b| <= |a| + |b| = 2 < 3 <= q` + `Int.eq_zero_of_abs_lt_dvd` |
| `legendreSym_of_generator` | `Zolotarev` | 31/285 | 31/285 | **19/175** | **-38.6%** | **-11.7%** | Replace quadratic-residue witness construction (`Units.mk0` / `Even (p - 1)`) with Euler's criterion (`legendreSym.eq_pow`) giving `p - 1 ∣ p / 2` contradiction |
| **Top-6 Subtotal** | **3 modules** | **335/3,893** | **325/3,808** | **159/1,884** | **-51.6%** | **-57.7%** | **−1,924 Stage 4 incremental tokens, 0 helpers added** |

### Readability & Surveyability Review (可讀性與可綜觀性簡評)

All six Stage 4 refactorings genuinely extracted cleaner textbook mathematical skeletons rather than packing tactics into opaque black-box automation: `sign_antiDiagReflect` dropped from 73 lines of manual double-product inversion arithmetic to a 14-line involution proof (`Equiv.Perm.sign_of_pow_two_eq_one` + unique fixed point `0`) that directly mirrors the paper's docstring, while `legendreSym_of_generator` replaced explicit square-root witness construction with Euler's criterion (`legendreSym.eq_pow`) giving an immediate `p - 1 ∣ p / 2` contradiction. Similarly, `int_cast_mem_ideal_span_iff_dvd` replaced the $\mathbb{Q}[X]$ Gauss-lemma detour with Mathlib's native `cyclotomic_eq_minpoly` + `minpoly.isIntegrallyClosed_dvd` over $\mathbb{Z}$, and `law_of_quadratic_reciprocity` eliminated a 24-branch `nlinarith` case explosion via the triangle inequality `|a - b| ≤ |a| + |b| = 2 < 3 ≤ q` (cutting heartbeats by **76.5%** from 34.5M to 8.1M). Across all six theorems, every proof now fits on a single screen (14–39 lines, strictly `≤ 100` chars/line), uses zero `grind`/`aesop` black-box crutches, and compiles **57.7% faster** in aggregate heartbeats than upstream.

## 4. Evidence-Based Architecture Decisions, L4 Benchmark & Engine v2 Upgrades

### Phase 1 L4 3-Model A/B/C Benchmark (6 Representative Theorems, `n=8`, `max_tokens=768`)

| Model | Quant | Load (s) | Decode (tok/s) | Shorter Samples (/48) | Kernel-Valid | Tokens Saved (50s) | Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| `Qwen/Qwen2.5-Coder-14B-Instruct-AWQ` | `awq_marlin` | 202.0 | 321.8 | 43/48 | **2** | **88** | **Pass 1 Primary** (best Lean 4.36.0 adherence) |
| `Qwen/Qwen3-14B-AWQ` | `awq_marlin` | 182.2 | 293.3 | 43/48 | **1** | **15** | **Pass 2 Specialist** (localized subgoal repair) |
| `Goedel-LM/Goedel-Prover-V2-8B` | `fp8` | 142.1 | 492.8 | 11/48 | **0** | **0** | Rejected (Lean 4.9 API hallucinations; 0 valid) |

### Engine v2 Upgrades Backported into `src/` (Phase 2)

Grounded in Phase 1 empirical telemetry (where whole-proof 14B sampling on proofs `> 20` lines produced near-zero net wins while localized subgoal feedback yielded 45.8% of Phase 1 token savings), we streamlined `src/` into Engine v2:
1. **Dynamic Proof Router (`metrics.route_declaration`, `--short-line-threshold 20`)**: Proofs `≤ 20` lines receive lightweight Stage 1 whole-theorem sampling + Stage 2 subgoals; proofs `> 20` lines bypass whole-theorem sampling entirely and channel 100% of L4 budget into Stage 2 InfoTree `have`/`suffices`/`calc` subgoal slicing + multi-round localized compiler-error feedback (`--subgoal-fb-rounds 2`).
2. **Live Stage 2 Subgoal Lemma Retrieval (`retriever.py` → `stage1_2_gpu_prover.py` & `stage2_subgoal_feedback.py`)**: `LocalLemmaRetriever` now indexes both imported Mathlib 4.36.0 modules AND paper-local declarations (`index_paper_modules`), and `query_for_subgoal` injects top-8 relevant signatures into every Stage 2 subgoal and error-feedback prompt (conditioned on the goal state and compiler error message).
3. **Built-in Pre-Acceptance Mathlib Style Gate (`metrics.check_mathlib_style` + `wrap_decl_proof_lines`)**: Candidates are auto-wrapped to `≤ 100` chars/line and vetted against `linter.style.longLine`, trailing whitespace, `linter.unusedSimpArgs` (`iff_true` in `simp [...]`), and non-terminal bare `simp` (`linter.flexible`) *before* kernel verification and Pareto scoring — eliminating post-build style rework.
4. **Anti-Gaming Helper Accounting (`metrics.compute_net_accounting`) & Expanded Unit Tests (`tests/test_metrics.py`)**: Accounts for every line and Lean token of any newly introduced `private lemma` helper in whole-paper net metrics; verified by `Ran 9 tests in 0.002s — OK`.

## 5. Per-Theorem Comparison Table (All 37 Declarations)

| # | Module | Declaration | Base L/Tok | New L/Tok | Tok Δ% | Base HB | New HB | HB Δ% | Winning Stage | Axiom Audit |
|---:|---|---|---:|---:|---:|---:|---:|---:|---|---|
| 1 | `Vandermonde` | `zeta_def` | 1/1 | 1/1 | +0.0% | 43,895 | 43,895 | +0.0% | `baseline` | PASS (choice) |
| 2 | `Vandermonde` | `isPrimitiveRoot_zeta` | 1/5 | 1/5 | +0.0% | 29,602 | 29,602 | +0.0% | `baseline` | PASS (choice) |
| 3 | `Vandermonde` | `vandermondeRoots_def` | 1/1 | 1/1 | +0.0% | 30,220 | 30,220 | +0.0% | `baseline` | PASS (foundational-only) |
| 4 | `Vandermonde` | `vandermondeRoots_apply` | 2/9 | 1/1 | -88.9% | 54,848 | 49,451 | -9.8% | `stage0` | PASS (foundational-only) |
| 5 | `Vandermonde` | `sum_range_pow_succ_eq` | 6/95 | 6/95 | +0.0% | 348,670 | 348,670 | +0.0% | `baseline` | PASS (foundational-only) |
| 6 | `Vandermonde` | `transpose_mul_vandermondeRoots_apply` | 23/249 | 19/236 | -5.2% | 801,387 | 736,554 | -8.1% | `stage1_qwen3_whole` | PASS (foundational-only) |
| 7 | `Vandermonde` | `antiDiagReflect_apply_zero` | 2/5 | 1/1 | -80.0% | 82,277 | 54,517 | -33.7% | `stage0` | PASS (propext) |
| 8 | `Vandermonde` | `antiDiagReflect_apply_of_ne_zero` | 2/7 | 1/7 | +0.0% | 134,367 | 134,369 | +0.0% | `stage1_whole` | PASS (propext) |
| 9 | `Vandermonde` | `sum_Ico_one_sub` | 27/253 | 24/245 | -3.2% | 4,044,129 | 4,026,510 | -0.4% | `stage1_whole` | PASS (propext) |
| 10 | `Vandermonde` | `sign_antiDiagReflect` | 73/770 | 14/135 | -82.5% | 4,359,556 | 971,412 | -77.7% | `stage4_flagship_refactor` | PASS (propext,sound) |
| 11 | `Vandermonde` | `det_vandermondeRoots_sq` | 48/439 | 26/248 | -43.5% | 7,377,525 | 4,816,084 | -34.7% | `stage4_flagship_refactor` | PASS (propext,sound) |
| 12 | `Vandermonde` | `det_vandermondeRoots_zeta_sq` | 1/13 | 1/13 | +0.0% | 109,406 | 109,406 | +0.0% | `baseline` | PASS (propext,choice,sound) |
| 13 | `Vandermonde` | `det_vandermondeRoots_sq_eq_prod_ne` | 72/952 | 57/681 | -28.5% | 2,984,874 | 3,146,338 | +5.4% | `stage2_subgoal_fb` | PASS (propext,sound) |
| 14 | `Zolotarev` | `det_vandermondeRoots_eq_prod` | 2/9 | 1/7 | -22.2% | 101,764 | 101,915 | +0.1% | `stage1_whole` | PASS (sound) |
| 15 | `Zolotarev` | `mulUnitsPerm_def` | 1/1 | 1/1 | +0.0% | 15,058 | 15,058 | +0.0% | `baseline` | PASS (foundational-only) |
| 16 | `Zolotarev` | `mulUnitsPerm_apply` | 1/1 | 1/1 | +0.0% | 74,635 | 74,635 | +0.0% | `baseline` | PASS (foundational-only) |
| 17 | `Zolotarev` | `mulZModPerm_def` | 1/1 | 1/1 | +0.0% | 14,711 | 14,711 | +0.0% | `baseline` | PASS (foundational-only) |
| 18 | `Zolotarev` | `mulZModPerm_apply` | 1/1 | 1/1 | +0.0% | 107,944 | 107,944 | +0.0% | `baseline` | PASS (foundational-only) |
| 19 | `Zolotarev` | `rowToZMod_apply` | 1/1 | 1/1 | +0.0% | 62,819 | 62,819 | +0.0% | `baseline` | PASS (foundational-only) |
| 20 | `Zolotarev` | `rowToZMod_mulFinPerm` | 2/5 | 2/5 | +0.0% | 499,607 | 499,607 | +0.0% | `baseline` | PASS (foundational-only) |
| 21 | `Zolotarev` | `sign_eq_neg_one_pow_inversions` | 41/542 | 38/524 | -3.3% | 1,101,094 | 1,200,046 | +9.0% | `stage1_qwen3_subgoal` | PASS (propext,sound) |
| 22 | `Zolotarev` | `sign_mulZModPerm_eq_sign_mulUnitsPerm` | 21/242 | 20/213 | -12.0% | 937,579 | 930,777 | -0.7% | `stage1_whole` | PASS (sound) |
| 23 | `Zolotarev` | `sign_mulFinPerm_eq_sign_mulUnitsPerm` | 7/72 | 7/72 | +0.0% | 387,621 | 387,621 | +0.0% | `baseline` | PASS (sound) |
| 24 | `Zolotarev` | `pow_eq_pow_of_modEq` | 6/57 | 4/47 | -17.5% | 147,036 | 158,367 | +7.7% | `stage1_whole` | PASS (foundational-only) |
| 25 | `Zolotarev` | `det_vandermondeRoots_pow` | 22/274 | 16/192 | -29.9% | 1,668,442 | 1,283,017 | -23.1% | `stage1_whole` | PASS (sound) |
| 26 | `Zolotarev` | `det_vandermondeRoots_pow_eq_neg_one_pow_inversions` | 4/14 | 4/14 | +0.0% | 1,086,722 | 1,086,722 | +0.0% | `baseline` | PASS (propext,sound) |
| 27 | `Zolotarev` | `sign_mulUnitsPerm_of_generator` | 28/251 | 21/212 | -15.5% | 1,431,006 | 1,124,394 | -21.4% | `stage1_subgoal` | PASS (propext,choice,sound) |
| 28 | `Zolotarev` | `legendreSym_of_generator` | 31/285 | 19/175 | -38.6% | 851,429 | 751,441 | -11.7% | `stage4_flagship_refactor` | PASS (choice,sound) |
| 29 | `Zolotarev` | `zolotarev_lemma` | 34/498 | 33/482 | -3.2% | 2,330,053 | 1,821,769 | -21.8% | `stage0` | PASS (propext,choice,sound) |
| 30 | `Zolotarev` | `zolotarev_lemma_int` | 8/140 | 8/140 | +0.0% | 492,463 | 492,463 | +0.0% | `baseline` | PASS (propext,choice,sound) |
| 31 | `QuadraticReciprocity` | `coe_detVInAdjoin` | 8/58 | 8/58 | +0.0% | 945,768 | 945,768 | +0.0% | `baseline` | PASS (sound) |
| 32 | `QuadraticReciprocity` | `coe_detVPowInAdjoin` | 11/87 | 10/81 | -6.9% | 1,557,751 | 1,367,116 | -12.2% | `stage1_whole` | PASS (sound) |
| 33 | `QuadraticReciprocity` | `int_cast_mem_ideal_span_iff_dvd` | 58/690 | 32/383 | -44.5% | 3,973,420 | 2,643,705 | -33.5% | `stage4_flagship_refactor` | PASS (propext,choice,sound) |
| 34 | `QuadraticReciprocity` | `detVPowInAdjoin_sub_detV_pow_mem_span` | 41/490 | 30/435 | -11.2% | 19,722,008 | 21,606,643 | +9.6% | `stage1_qwen3_subgoal` | PASS (propext,choice,sound) |
| 35 | `QuadraticReciprocity` | `legendreSym_congr_detV_pow` | 78/1026 | 39/561 | -45.3% | 9,592,013 | 8,380,665 | -12.6% | `stage4_flagship_refactor` | PASS (propext,choice,sound) |
| 36 | `QuadraticReciprocity` | `detV_pow_congr_legendreSym` | 59/773 | 50/727 | -6.0% | 7,085,533 | 6,746,562 | -4.8% | `stage1_subgoal` | PASS (propext,sound) |
| 37 | `QuadraticReciprocity` | `law_of_quadratic_reciprocity` | 47/683 | 29/382 | -44.1% | 34,516,145 | 8,105,564 | -76.5% | `stage4_flagship_refactor` | PASS (propext,choice,sound) |

## 6. Independent End-to-End Verification Evidence (`verify_submission.sh`)

- **Byte-identical declaration headers verified**: **True** (37 declarations checked, 22 modified, 0 `def`/`theorem`/`lemma` header lines altered, 0 added helper lemmas).

### Upstream Paper `git diff --stat`

```text
 .../arxiv_2610_35990/QuadraticReciprocity.lean     | 306 +++++++--------------
 .../Papers/arxiv_2610_35990/Vandermonde.lean       | 235 +++++-----------
 .../Papers/arxiv_2610_35990/Zolotarev.lean         | 114 +++-----
 3 files changed, 207 insertions(+), 448 deletions(-)
```

### `lake_build` (`rc=0`, `11.34s`, `ok=True`)

```text
✔ [5706/5712] Built Papers.arxiv_2610_35990.Vandermonde (2.4s)
✔ [5708/5712] Built Papers.arxiv_2610_35990.Zolotarev (2.2s)
✔ [5710/5712] Built Papers.arxiv_2610_35990.QuadraticReciprocity (4.1s)
Build completed successfully (5712 jobs).
```

### `lake_axioms` (`rc=0`, `4.3s`, `ok=True`)

```text
duplicate-declarations: checked 3 local modules and 4566 dependency modules; no duplicate declarations.
axioms: audited 111 declaration(s) in [Papers]; all within foundational axioms [propext, Classical.choice, Quot.sound] + 0 valid PaperLib megatheorem(s).
axioms-used: ["propext","Classical.choice","Quot.sound"]
```

### `lake_module_system` (`rc=0`, `1.59s`, `ok=True`)

```text
module-system: all 3 module(s) under [Papers.arxiv_2610_35990.Vandermonde, Papers.arxiv_2610_35990.Zolotarev, Papers.arxiv_2610_35990.QuadraticReciprocity] opt into the module system.
```

### `lake_runLinter` (`rc=0`, `3.63s`, `ok=True`)

```text
[Papers.arxiv_2610_35990.Zolotarev, Papers.arxiv_2610_35990.Vandermonde, Papers.arxiv_2610_35990.QuadraticReciprocity] Axiom audit: 111 declarations checked; axioms used: [Quot.sound, Classical.choice, propext]
-- Linting passed for Papers.arxiv_2610_35990.Zolotarev, Papers.arxiv_2610_35990.Vandermonde, Papers.arxiv_2610_35990.QuadraticReciprocity.
```

### `print_axioms` (`rc=0`, `3.28s`, `ok=True`)

```text
'Papers.arxiv_2610_35990.det_vandermondeRoots_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Papers.arxiv_2610_35990.det_vandermondeRoots_sq_eq_prod_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Papers.arxiv_2610_35990.zolotarev_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Papers.arxiv_2610_35990.int_cast_mem_ideal_span_iff_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Papers.arxiv_2610_35990.legendreSym_congr_detV_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Papers.arxiv_2610_35990.detV_pow_congr_legendreSym' depends on axioms: [propext, Classical.choice, Quot.sound]
'Papers.arxiv_2610_35990.law_of_quadratic_reciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Residual Uncompressed / Minimal-Gain Cases (Post-Phase 2)

After Phase 2, all 6 previously bottlenecked long theorems achieved **38.6%–82.5% token reduction** (**−51.6% aggregate tokens, −57.7% aggregate heartbeats**). Remaining non-trivial proofs (`≥ 6` tokens) with `< 5%` reduction are mostly short near-optimal lemmas or mid-length `Finset` chains:

| Declaration | Module | Base L/Tok | New L/Tok | Tok Δ% | Assessment |
|---|---|---:|---:|---:|---|
| `sum_range_pow_succ_eq` | `Vandermonde` | 6/95 | 6/95 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |
| `antiDiagReflect_apply_of_ne_zero` | `Vandermonde` | 2/7 | 1/7 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |
| `sum_Ico_one_sub` | `Vandermonde` | 27/253 | 24/245 | -3.2% | Mid-length `Finset`/group tactic chain (future Stage 4 / Engine v2 candidate) |
| `det_vandermondeRoots_zeta_sq` | `Vandermonde` | 1/13 | 1/13 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |
| `sign_eq_neg_one_pow_inversions` | `Zolotarev` | 41/542 | 38/524 | -3.3% | Mid-length `Finset`/group tactic chain (future Stage 4 / Engine v2 candidate) |
| `sign_mulFinPerm_eq_sign_mulUnitsPerm` | `Zolotarev` | 7/72 | 7/72 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |
| `det_vandermondeRoots_pow_eq_neg_one_pow_inversions` | `Zolotarev` | 4/14 | 4/14 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |
| `zolotarev_lemma` | `Zolotarev` | 34/498 | 33/482 | -3.2% | Mid-length `Finset`/group tactic chain (future Stage 4 / Engine v2 candidate) |
| `zolotarev_lemma_int` | `Zolotarev` | 8/140 | 8/140 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |
| `coe_detVInAdjoin` | `QuadraticReciprocity` | 8/58 | 8/58 | -0.0% | Near-minimal idiomatic proof (direct 1–8 line Mathlib lemma application) |

## 8. Closing Hygiene Proof

### `colab_list_runtimes` Verification (Post-Teardown, Zero GPU Used in Phase 2)

```json
{}
```

### `git status` in `wonderfull` Delivery Branch (`feat/lean4-gpu-compressor-mvp`)

```text
On branch feat/lean4-gpu-compressor-mvp
nothing to commit, working tree clean
```

Tracked deliverables verified: 37 files (0 `.lake/`, 0 `build/`, 0 `.olean`/`.ilean`, 0 `.log`, 0 model weights, 0 upstream repo clones, 0 GPU minutes used in Phase 2).
