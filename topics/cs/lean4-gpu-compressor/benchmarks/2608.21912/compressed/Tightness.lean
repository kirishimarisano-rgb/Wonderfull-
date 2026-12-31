module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Yuto Nakashima, Shunsuke
   Inenaga, "The Parameterized Periodicity Lemma", arXiv:2608.21912,
   https://arxiv.org/abs/2608.21912. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21912.Defs
public import Papers.arxiv_2608_21912.Periodicity

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tightness of the Parameterized Periodicity Lemma

This module formalizes Section 4 (Theorem 2) of Rikuya Hamai, Yuto Nakashima, and Shunsuke
Inenaga, *The Parameterized Periodicity Lemma* (`arXiv:2608.21912`), constructing matching
lower-bound strings of length `p + q + d * (σ - 3)` for every `σ ≥ 2` and every `d = n ≥ 1`
(with `p = 2 * n` and `q = 3 * n`), together with concrete non-vacuity witnesses for Theorem 1.

## Main definitions

* `Papers.arxiv_2608_21912.blockString`: repeats each symbol of a template string `n` times in
  contiguous blocks.
* `Papers.arxiv_2608_21912.tightnessString`: the explicit Section 4 lower-bound string over
  `Fin σ` of length `(σ + 2) * n` for `σ ≥ 2` and `n ≥ 1`.

## Main results

* `Papers.arxiv_2608_21912.theorem_tightness_parametric`: for every `σ ≥ 2` and `n ≥ 1`,
  `tightnessString hσ n` over `Fin σ` has `σ` distinct letters, parameterized periods `p = 2 * n`
  and `q = 3 * n` with `d = gcd p q = n`, length `p + q + d * (σ - 3)`, and `¬ IsParamPeriod s d`.
* `Papers.arxiv_2608_21912.theorem_tightness`: **Theorem 2** (Section 4), showing for any
  `σ ≥ 2` and any alphabet `α` containing at least `σ` distinct letters (`Fin σ ↪ α`) that
  matching lower-bound instances exist for Theorem 1.
* `Papers.arxiv_2608_21912.witness_theorem_periodicity_nonvacuous`: concrete non-degenerate
  intended-domain witness inhabiting all hypotheses of Theorem 1 with non-trivial bijections.
-/

public section

namespace Papers.arxiv_2608_21912

section BlockStrings

variable {α : Type*}

/-- Repeat each character of `blocks` `n` times consecutively:
for `blocks = [a_1, ..., a_k]`, produces `a_1^n ... a_k^n` of length `k * n`. -/
def blockString (blocks : List α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin (blocks.length * n) ↦
    blocks[i.1 / n]'(Nat.div_lt_of_lt_mul (Nat.mul_comm blocks.length n ▸ i.2))

@[simp]
theorem blockString_length (blocks : List α) (n : ℕ) :
    (blockString blocks n).length = blocks.length * n := by
  simp [blockString]

theorem blockString_getElem (blocks : List α) (n : ℕ) {i : ℕ}
    (hi : i < (blockString blocks n).length) :
    (blockString blocks n)[i]'hi =
      blocks[i / n]'(Nat.div_lt_of_lt_mul
        (Nat.mul_comm blocks.length n ▸ (blockString_length blocks n ▸ hi))) := by
  simp [blockString]

/-- For `1 ≤ n`, `blockString blocks n` has the exact same alphabet as `blocks`. -/
theorem stringAlphabet_blockString (blocks : List α) {n : ℕ} (hn : 1 ≤ n) :
    stringAlphabet (blockString blocks n) = stringAlphabet blocks := by
  ext a
  simp only [mem_stringAlphabet_iff]
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [blockString_getElem]
    exact List.getElem_mem _
  · intro ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hidx : j * n < (blockString blocks n).length := by
      rw [blockString_length]
      exact Nat.mul_lt_mul_of_pos_right hj hn
    have hmem := List.getElem_mem hidx
    rw [blockString_getElem] at hmem
    have hdiv : j * n / n = j := Nat.mul_div_cancel j hn
    simpa [hdiv] using hmem

/-- A parameterized period `k` of `blocks` lifts to a parameterized period `k * n` of
`blockString blocks n`. -/
theorem isParamPeriodWith_blockString {blocks : List α} {f : Equiv.Perm α} {k n : ℕ}
    (hk : IsParamPeriodWith blocks f k) (hn : 1 ≤ n) :
    IsParamPeriodWith (blockString blocks n) f (k * n) := by
  rw [isParamPeriodWith_iff_getElem]
  have hk_pos : 1 ≤ k := hk.pos
  have hk_le : k ≤ blocks.length := hk.le_length
  refine ⟨Nat.mul_pos hk_pos hn, by rw [blockString_length]; exact Nat.mul_le_mul_right n hk_le,
    ?_⟩
  intro i hi
  rw [blockString_getElem, blockString_getElem]
  rw [blockString_length] at hi
  have hdiv : (i + k * n) / n = i / n + k := Nat.add_mul_div_right i k hn
  have hlt : i / n + k < blocks.length := by
    rw [← hdiv]
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm blocks.length n ▸ hi)
  have hstep := fact_paramPeriod_getElem hk (i := i / n) (by omega)
  simpa [hdiv] using hstep

/-- If `n` is a parameterized period of `blockString blocks n` (with `1 ≤ n`), then `1` is a
parameterized period of `blocks`. -/
theorem isParamPeriod_one_of_blockString {blocks : List α} {n : ℕ} (hn : 1 ≤ n)
    (hper : IsParamPeriod (blockString blocks n) n) :
    IsParamPeriod blocks 1 := by
  obtain ⟨h, hh⟩ := hper.exists_perm
  have hbl_pos : 1 ≤ blocks.length := by
    have hle : n ≤ blocks.length * n := by
      rw [← blockString_length]
      exact hh.le_length
    by_contra h0
    have : blocks.length = 0 := by omega
    rw [this, Nat.zero_mul] at hle
    omega
  refine isParamPeriod_iff.2 ⟨h, isParamPeriodWith_iff_getElem.2 ⟨le_rfl, hbl_pos, fun j hj ↦ ?_⟩⟩
  have hidx : j * n + n < (blockString blocks n).length := by
    rw [blockString_length, ← Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right hj hn
  have hstep := fact_paramPeriod_getElem hh (i := j * n) (by omega)
  rw [blockString_getElem, blockString_getElem] at hstep
  have hdiv1 : j * n / n = j := Nat.mul_div_cancel j hn
  have hdiv2 : (j * n + n) / n = j + 1 := by
    rw [← Nat.succ_mul]
    exact Nat.mul_div_cancel (j + 1) hn
  simpa [hdiv1, hdiv2] using hstep

end BlockStrings

section TightnessConstructions

/-- Block template for $\sigma = 2$: `a₁ a₂ a₂ a₁` over `Fin 2`. -/
def binaryTemplate : List (Fin 2) :=
  [0, 1, 1, 0]

/-- Block template for $\sigma \ge 3$: `a₁ a₂ ... a_σ a₂ a₁` over `Fin σ`. -/
def generalTemplate (σ : ℕ) (hσ : 3 ≤ σ) : List (Fin σ) :=
  List.finRange σ ++ [⟨1, by omega⟩, ⟨0, by omega⟩]

/-- The explicit Section 4 lower-bound string over `Fin σ` of length `(σ + 2) * n`
for `σ ≥ 2` and `n ≥ 1`. -/
def tightnessString {σ : ℕ} (hσ : 2 ≤ σ) (n : ℕ) : List (Fin σ) :=
  if h3 : 3 ≤ σ then
    blockString (generalTemplate σ h3) n
  else
    blockString (binaryTemplate.map (Fin.cast (by omega : 2 = σ))) n

private theorem binaryTemplate_alphabet : stringAlphabet binaryTemplate = Set.univ := by
  ext x
  simp only [mem_stringAlphabet_iff, binaryTemplate, Set.mem_univ, iff_true]
  match x with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp

private theorem binaryTemplate_period_two : IsParamPeriod binaryTemplate 2 := by
  refine isParamPeriod_iff.2
    ⟨Equiv.swap 0 1, isParamPeriodWith_iff_getElem.2 ⟨by omega, by decide, fun i hi ↦ ?_⟩⟩
  have hi2 : i = 0 ∨ i = 1 := by
    simp only [binaryTemplate, List.length_cons, List.length_nil] at hi
    omega
  rcases hi2 with rfl | rfl <;> simp [binaryTemplate]

private theorem binaryTemplate_period_three : IsParamPeriod binaryTemplate 3 := by
  refine isParamPeriod_iff.2
    ⟨1, isParamPeriodWith_iff_getElem.2 ⟨by omega, by decide, fun i hi ↦ ?_⟩⟩
  have hi0 : i = 0 := by
    simp only [binaryTemplate, List.length_cons, List.length_nil] at hi
    omega
  subst hi0
  simp [binaryTemplate]

private theorem binaryTemplate_not_period_one : ¬ IsParamPeriod binaryTemplate 1 := by
  intro hper
  obtain ⟨h, hh⟩ := hper.exists_perm
  have h1 : h (1 : Fin 2) = 1 := fact_paramPeriod_getElem hh (i := 1) (by decide)
  have h2 : h (1 : Fin 2) = 0 := fact_paramPeriod_getElem hh (i := 2) (by decide)
  have : (1 : Fin 2) = 0 := h1.symm.trans h2
  exact absurd this (by decide)

private def generalPermF (σ : ℕ) (hσ : 3 ≤ σ) : Equiv.Perm (Fin σ) where
  toFun j :=
    if h : j.1 + 2 < σ then ⟨j.1 + 2, h⟩
    else if j.1 = σ - 2 then ⟨1, by omega⟩
    else ⟨0, by omega⟩
  invFun j :=
    if j.1 = 0 then ⟨σ - 1, by omega⟩
    else if j.1 = 1 then ⟨σ - 2, by omega⟩
    else ⟨j.1 - 2, by omega⟩
  left_inv j := by
    have hj := j.2
    ext
    dsimp only
    split_ifs <;> dsimp only at * <;> omega
  right_inv j := by
    have hj := j.2
    ext
    dsimp only
    by_cases h0 : j.1 = 0
    · simp only [ite_eq_left h0]
      have ha : ¬ (σ - 1) + 2 < σ := by omega
      have hb : ¬ σ - 1 = σ - 2 := by omega
      simp [ha, hb, h0]
    · by_cases h1 : j.1 = 1
      · simp only [ite_eq_right h0, ite_eq_left h1]
        have ha : ¬ (σ - 2) + 2 < σ := by omega
        simp [ha, h1]
      · simp only [ite_eq_right h0, ite_eq_right h1]
        have ha : (j.1 - 2) + 2 < σ := by omega
        simp only [dite_eq_left ha]
        omega

private def generalPermG (σ : ℕ) (hσ : 3 ≤ σ) : Equiv.Perm (Fin σ) where
  toFun j :=
    if h : j.1 + 3 < σ then ⟨j.1 + 3, h⟩
    else if j.1 = σ - 3 then ⟨1, by omega⟩
    else if j.1 = σ - 2 then ⟨0, by omega⟩
    else ⟨2, by omega⟩
  invFun j :=
    if j.1 = 0 then ⟨σ - 2, by omega⟩
    else if j.1 = 1 then ⟨σ - 3, by omega⟩
    else if j.1 = 2 then ⟨σ - 1, by omega⟩
    else ⟨j.1 - 3, by omega⟩
  left_inv j := by
    have hj := j.2
    ext
    dsimp only
    split_ifs <;> dsimp only at * <;> omega
  right_inv j := by
    have hj := j.2
    ext
    dsimp only
    by_cases h0 : j.1 = 0
    · simp only [ite_eq_left h0]
      have ha : ¬ (σ - 2) + 3 < σ := by omega
      have hb : ¬ σ - 2 = σ - 3 := by omega
      simp [ha, hb, h0]
    · by_cases h1 : j.1 = 1
      · simp only [ite_eq_right h0, ite_eq_left h1]
        have ha : ¬ (σ - 3) + 3 < σ := by omega
        simp [ha, h1]
      · by_cases h2 : j.1 = 2
        · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
          have ha : ¬ (σ - 1) + 3 < σ := by omega
          have hb : ¬ σ - 1 = σ - 3 := by omega
          have hc : ¬ σ - 1 = σ - 2 := by omega
          simp [ha, hb, hc, h2]
        · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
          have ha : (j.1 - 3) + 3 < σ := by omega
          simp only [dite_eq_left ha]
          omega

private theorem generalTemplate_length (σ : ℕ) (hσ : 3 ≤ σ) :
    (generalTemplate σ hσ).length = σ + 2 := by
  simp [generalTemplate]

private theorem generalTemplate_getElem_lt {σ : ℕ} (hσ : 3 ≤ σ) {j : ℕ} (hj : j < σ) :
    (generalTemplate σ hσ)[j]'(by rw [generalTemplate_length]; omega) = ⟨j, hj⟩ := by
  simp only [generalTemplate]
  rw [List.getElem_append_left (by simp [hj]), List.getElem_finRange]
  rfl

private theorem generalTemplate_getElem_sigma {σ : ℕ} (hσ : 3 ≤ σ) :
    (generalTemplate σ hσ)[σ]'(by rw [generalTemplate_length]; omega) = ⟨1, by omega⟩ := by
  simp only [generalTemplate]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem generalTemplate_getElem_sigma_succ {σ : ℕ} (hσ : 3 ≤ σ) :
    (generalTemplate σ hσ)[σ + 1]'(by rw [generalTemplate_length]; omega) = ⟨0, by omega⟩ := by
  simp only [generalTemplate]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem generalTemplate_alphabet (σ : ℕ) (hσ : 3 ≤ σ) :
    stringAlphabet (generalTemplate σ hσ) = Set.univ := by
  ext x
  simp [generalTemplate]

private theorem generalTemplate_period_two (σ : ℕ) (hσ : 3 ≤ σ) :
    IsParamPeriod (generalTemplate σ hσ) 2 := by
  refine isParamPeriod_iff.2 ⟨generalPermF σ hσ, isParamPeriodWith_iff_getElem.2
    ⟨by omega, by rw [generalTemplate_length]; omega, fun j hj ↦ ?_⟩⟩
  rw [generalTemplate_length] at hj
  have hj_lt : j < σ := by omega
  rw [generalTemplate_getElem_lt hσ hj_lt]
  by_cases h1 : j + 2 < σ
  · rw [generalTemplate_getElem_lt hσ h1]
    ext
    simp only [generalPermF, Equiv.coe_fn_mk, dite_eq_left h1]
  · by_cases h2 : j = σ - 2
    · have hj2 : j + 2 = σ := by omega
      have hr : (generalTemplate σ hσ)[j + 2]'(by rw [generalTemplate_length]; omega) =
          ⟨1, by omega⟩ := by
        simpa [hj2] using generalTemplate_getElem_sigma hσ
      rw [hr]
      ext
      simp only [generalPermF, Equiv.coe_fn_mk, dite_eq_right h1, ite_eq_left h2]
    · have hj2 : j + 2 = σ + 1 := by omega
      have hr : (generalTemplate σ hσ)[j + 2]'(by rw [generalTemplate_length]; omega) =
          ⟨0, by omega⟩ := by
        simpa [hj2] using generalTemplate_getElem_sigma_succ hσ
      rw [hr]
      ext
      simp only [generalPermF, Equiv.coe_fn_mk, dite_eq_right h1, ite_eq_right h2]

private theorem generalTemplate_period_three (σ : ℕ) (hσ : 3 ≤ σ) :
    IsParamPeriod (generalTemplate σ hσ) 3 := by
  refine isParamPeriod_iff.2 ⟨generalPermG σ hσ, isParamPeriodWith_iff_getElem.2
    ⟨by omega, by rw [generalTemplate_length]; omega, fun j hj ↦ ?_⟩⟩
  rw [generalTemplate_length] at hj
  have hj_lt : j < σ := by omega
  rw [generalTemplate_getElem_lt hσ hj_lt]
  by_cases h1 : j + 3 < σ
  · rw [generalTemplate_getElem_lt hσ h1]
    ext
    simp only [generalPermG, Equiv.coe_fn_mk, dite_eq_left h1]
  · by_cases h2 : j = σ - 3
    · have hj3 : j + 3 = σ := by omega
      have hr : (generalTemplate σ hσ)[j + 3]'(by rw [generalTemplate_length]; omega) =
          ⟨1, by omega⟩ := by
        simpa [hj3] using generalTemplate_getElem_sigma hσ
      rw [hr]
      ext
      simp only [generalPermG, Equiv.coe_fn_mk, dite_eq_right h1, ite_eq_left h2]
    · have hj3 : j = σ - 2 := by omega
      have hj4 : j + 3 = σ + 1 := by omega
      have hr : (generalTemplate σ hσ)[j + 3]'(by rw [generalTemplate_length]; omega) =
          ⟨0, by omega⟩ := by
        simpa [hj4] using generalTemplate_getElem_sigma_succ hσ
      rw [hr]
      ext
      simp only [generalPermG, Equiv.coe_fn_mk, dite_eq_right h1, ite_eq_right h2, ite_eq_left hj3]

private theorem generalTemplate_not_period_one (σ : ℕ) (hσ : 3 ≤ σ) :
    ¬ IsParamPeriod (generalTemplate σ hσ) 1 := by
  intro hper
  obtain ⟨h, hh⟩ := hper.exists_perm
  have h1 := fact_paramPeriod_getElem hh (i := 1) (by rw [generalTemplate_length]; omega)
  rw [generalTemplate_getElem_lt hσ (by omega), generalTemplate_getElem_lt hσ (by omega)] at h1
  have h2 := fact_paramPeriod_getElem hh (i := σ) (by rw [generalTemplate_length]; omega)
  rw [generalTemplate_getElem_sigma hσ, generalTemplate_getElem_sigma_succ hσ] at h2
  have heq : (⟨2, by omega⟩ : Fin σ) = ⟨0, by omega⟩ := h1.symm.trans h2
  have hval : (2 : ℕ) = 0 := congrArg Fin.val heq
  omega

/-- **Theorem 2 (parametric version over `Fin σ`, Section 4)**:
for every `σ ≥ 2` and every `n ≥ 1`, letting `s = tightnessString hσ n`, `p = 2 * n`,
`q = 3 * n`, and `d = Nat.gcd p q` (which equals `n`), we have `|Σ_s| = σ`, `p ∥ s`, `q ∥ s`,
`(s.length : ℤ) = (p : ℤ) + q + d * (σ - 3)`, and `¬ (d ∥ s)`. -/
theorem theorem_tightness_parametric {σ : ℕ} (hσ : 2 ≤ σ) {n : ℕ} (hn : 1 ≤ n) :
    let s := tightnessString hσ n
    let p := 2 * n
    let q := 3 * n
    let d := Nat.gcd p q
    (stringAlphabet s).ncard = σ ∧
      IsParamPeriod s p ∧
      IsParamPeriod s q ∧
      d = n ∧
      (s.length : ℤ) = (p : ℤ) + (q : ℤ) + (d : ℤ) * ((σ : ℤ) - 3) ∧
      ¬ IsParamPeriod s d := by
  have hd_eq : Nat.gcd (2 * n) (3 * n) = n := by
    rw [Nat.gcd_mul_right, show Nat.gcd 2 3 = 1 from rfl, Nat.one_mul]
  have hlen_z : ∀ L : ℕ, L = (σ + 2) * n →
      (L : ℤ) = ((2 * n : ℕ) : ℤ) + ((3 * n : ℕ) : ℤ) + (n : ℤ) * ((σ : ℤ) - 3) := by
    rintro _ rfl
    simp only [Int.natCast_mul, Int.natCast_add]
    rw [Int.add_mul, Int.mul_sub, Int.mul_comm (n : ℤ) (σ : ℤ)]; omega
  have go : ∀ (tmpl : List (Fin σ)),
      stringAlphabet tmpl = Set.univ → IsParamPeriod tmpl 2 → IsParamPeriod tmpl 3 →
      tmpl.length = σ + 2 → ¬ IsParamPeriod tmpl 1 →
      (stringAlphabet (blockString tmpl n)).ncard = σ ∧
        IsParamPeriod (blockString tmpl n) (2 * n) ∧ IsParamPeriod (blockString tmpl n) (3 * n) ∧
        Nat.gcd (2 * n) (3 * n) = n ∧
        ((blockString tmpl n).length : ℤ) =
          ((2 * n : ℕ) : ℤ) + ((3 * n : ℕ) : ℤ) +
            (Nat.gcd (2 * n) (3 * n) : ℤ) * ((σ : ℤ) - 3) ∧
        ¬ IsParamPeriod (blockString tmpl n) (Nat.gcd (2 * n) (3 * n)) := by
    intro tmpl halph h2 h3 htlen hnot1
    obtain ⟨_, hf⟩ := h2.exists_perm
    obtain ⟨_, hg⟩ := h3.exists_perm
    refine ⟨?_, (isParamPeriodWith_blockString hf hn).isParamPeriod,
      (isParamPeriodWith_blockString hg hn).isParamPeriod, hd_eq, ?_, ?_⟩
    · rw [stringAlphabet_blockString _ hn, halph]; simp [Set.ncard_univ]
    · rw [hd_eq]; exact hlen_z _ (by rw [blockString_length, htlen])
    · rw [hd_eq]; exact fun h ↦ hnot1 (isParamPeriod_one_of_blockString hn h)
  by_cases h3 : 3 ≤ σ
  · dsimp only
    simpa only [tightnessString, dite_eq_left h3] using go (generalTemplate σ h3)
      (generalTemplate_alphabet σ h3) (generalTemplate_period_two σ h3)
      (generalTemplate_period_three σ h3) (generalTemplate_length σ h3)
      (generalTemplate_not_period_one σ h3)
  · have hσ2 : σ = 2 := by omega
    subst hσ2
    dsimp only
    simp only [tightnessString, dite_eq_right (show ¬ 3 ≤ 2 by omega)]
    have hcast : binaryTemplate.map (Fin.cast rfl) = binaryTemplate := by simp
    rw [hcast]
    exact go binaryTemplate binaryTemplate_alphabet binaryTemplate_period_two
      binaryTemplate_period_three rfl binaryTemplate_not_period_one

private theorem transport_isParamPeriod_embedding {α β : Type*} (e : α ↪ β) {s : List α} {p : ℕ} :
    IsParamPeriod (s.map e) p ↔ IsParamPeriod s p := by
  classical
  constructor
  · intro hper
    obtain ⟨f₀, hf₀, _⟩ := fact_restrict_alphabet hper
    have hmap : stringAlphabet (s.map e) = e '' stringAlphabet s := stringAlphabet_map e s
    have hmem_img : ∀ {b}, b ∈ stringAlphabet (s.map e) → ∃ a ∈ stringAlphabet s, e a = b :=
      fun hb ↦ by rwa [hmap] at hb
    let eS : (stringAlphabet s : Set α) ≃ (stringAlphabet (s.map e) : Set β) :=
      { toFun := fun x ↦ ⟨e x.1, by rw [hmap]; exact Set.mem_image_of_mem e x.2⟩
        invFun := fun y ↦ ⟨(hmem_img y.2).choose, (hmem_img y.2).choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (e.injective
          (hmem_img (b := e x.1) (by rw [hmap]; exact Set.mem_image_of_mem e x.2)).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext (hmem_img y.2).choose_spec.2 }
    let g₀ : Equiv.Perm (stringAlphabet s) := eS.trans (f₀.trans eS.symm)
    refine isParamPeriod_iff.2 ⟨combinePerm (stringAlphabet s) g₀ 1,
      isParamPeriodWith_iff_getElem.2 ⟨hper.pos, by simpa using hper.le_length, fun i hi ↦ ?_⟩⟩
    rw [combinePerm_apply_of_mem g₀ 1 (getElem_mem_stringAlphabet (by omega))]
    apply e.injective
    have h1 := hf₀ i (by simpa using hi)
    simp only [List.getElem_map] at h1
    have h2 : e (g₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩).1 =
        (f₀ (eS ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩)).1 := by
      simpa [g₀, eS] using congrArg Subtype.val
        (eS.apply_symm_apply (f₀ (eS ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩)))
    exact h2.trans h1
  · intro hper
    obtain ⟨f, hf⟩ := hper.exists_perm
    let eRange : α ≃ Set.range e := Equiv.ofInjective e e.injective
    let fRange : Equiv.Perm (Set.range e) := eRange.symm.trans (f.trans eRange)
    refine isParamPeriod_iff.2 ⟨combinePerm (Set.range e) fRange 1, isParamPeriodWith_iff_getElem.2
      ⟨hf.pos, by simpa using hf.le_length, fun i hi ↦ ?_⟩⟩
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    rw [combinePerm_apply_of_mem fRange 1 ⟨s[i]'(by omega), rfl⟩]
    have hsymm : eRange.symm ⟨e (s[i]'(by omega)), ⟨s[i]'(by omega), rfl⟩⟩ = s[i]'(by omega) :=
      eRange.injective (by ext; simp only [Equiv.apply_symm_apply]; rfl)
    simp only [fRange, Equiv.trans_apply, hsymm, fact_paramPeriod_getElem hf (i := i) (by omega)]
    rfl

/-- **Theorem 2** (Section 4 — *Tightness of the bound*):
for any `σ ≥ 2`, any alphabet `α` with at least `σ` distinct letters (`e : Fin σ ↪ α`), and any
positive integer `n ≥ 1`, there exist a string `s : List α` and positive integers `p, q` with
`d = gcd p q = n` such that `|Σ_s| = σ`, `p ∥ s`, `q ∥ s`,
`(s.length : ℤ) = (p : ℤ) + q + d * (σ - 3)`, and `¬ (d ∥ s)`. -/
theorem theorem_tightness {α : Type*} {σ : ℕ} (hσ : 2 ≤ σ) (e : Fin σ ↪ α)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (s : List α) (p q : ℕ),
      (stringAlphabet s).ncard = σ ∧
      IsParamPeriod s p ∧
      IsParamPeriod s q ∧
      Nat.gcd p q = n ∧
      (s.length : ℤ) =
        (p : ℤ) + (q : ℤ) + (Nat.gcd p q : ℤ) * ((σ : ℤ) - 3) ∧
      ¬ IsParamPeriod s (Nat.gcd p q) := by
  obtain ⟨hcard, hp, hq, hd, hlen, hnot⟩ := theorem_tightness_parametric hσ hn
  refine ⟨(tightnessString hσ n).map e, 2 * n, 3 * n, ?_, ?_, ?_, hd, ?_, ?_⟩
  · rw [stringAlphabet_ncard_map_of_injective e.injective]
    exact hcard
  · exact (transport_isParamPeriod_embedding e).2 hp
  · exact (transport_isParamPeriod_embedding e).2 hq
  · rw [List.length_map]
    exact hlen
  · intro hper
    exact hnot ((transport_isParamPeriod_embedding e).1 hper)

end TightnessConstructions

section NonVacuityWitnesses

/-- Non-degenerate intended-domain witness for **Theorem 1** (`thm:periodicity`) with `σ = 4`,
`p = 2`, `q = 3`, `d = 1`, `|s| = 7 = p + q + d * (σ - 3) + 1`, and a non-identity cyclic
bijection. -/
theorem witness_theorem_periodicity_nonvacuous :
    ∃ (s : List (Fin 4)) (p q : ℕ),
      (stringAlphabet s).ncard = 4 ∧
      IsParamPeriod s p ∧
      IsParamPeriod s q ∧
      Nat.gcd p q = 1 ∧
      (p : ℤ) + (q : ℤ) + (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤
        (s.length : ℤ) ∧
      IsParamPeriod s (Nat.gcd p q) := by
  let s : List (Fin 4) := [0, 1, 2, 3, 0, 1, 2]
  have hslen : s.length = 7 := rfl
  have hcard : (stringAlphabet s).ncard = 4 := by
    have huniv : stringAlphabet s = Set.univ := by
      ext x; match x with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [s]
    simp [huniv, Set.ncard_univ]
  have hper : ∀ (k : ℕ) (fk : Fin 4), 1 ≤ k → k ≤ 7 →
      (∀ i (hi : i + k < 7), s[i]'(by omega) + fk = s[i + k]'(by omega)) → IsParamPeriod s k :=
    fun k fk hk1 hk7 hstep ↦ isParamPeriod_iff.2 ⟨Equiv.addRight fk,
      isParamPeriodWith_iff_getElem.2 ⟨hk1, hk7, fun i hi ↦ hstep i hi⟩⟩
  have hp : IsParamPeriod s 2 := hper 2 2 (by omega) (by omega) (fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i =
      4) with rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hq : IsParamPeriod s 3 := hper 3 3 (by omega) (by omega) (fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl)
  have hlen : (2 : ℤ) + 3 + (Nat.gcd 2 3 : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤
      s.length := by rw [hcard]; decide
  exact ⟨s, 2, 3, hcard, hp, hq, rfl, hlen, theorem_periodicity hp hq hlen⟩

/-- Non-degenerate binary witness for **Theorem 1** (`σ = 2`, `p = 2`, `q = 3`, `d = 1`,
`|s| = 5 = p + q - d + 1`) with non-identity alternating involution. -/
theorem witness_theorem_periodicity_binary_nonvacuous :
    ∃ (s : List (Fin 2)) (p q : ℕ),
      (stringAlphabet s).ncard = 2 ∧
      IsParamPeriod s p ∧
      IsParamPeriod s q ∧
      (p : ℤ) + (q : ℤ) + (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤
        (s.length : ℤ) ∧
      IsParamPeriod s (Nat.gcd p q) := by
  let s : List (Fin 2) := [0, 1, 0, 1, 0]
  have hcard : (stringAlphabet s).ncard = 2 := by
    have huniv : stringAlphabet s = Set.univ := by
      ext x
      match x with
      | ⟨0, _⟩ => simp [s]
      | ⟨1, _⟩ => simp [s]
    rw [huniv]
    simp [Set.ncard_univ]
  have hp : IsParamPeriod s 2 := by
    refine isParamPeriod_iff.2
      ⟨1, isParamPeriodWith_iff_getElem.2 ⟨by omega, by decide, fun i hi ↦ ?_⟩⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [s, List.length_cons, List.length_nil] at hi
      omega
    rcases hi3 with rfl | rfl | rfl <;> rfl
  have hq : IsParamPeriod s 3 := by
    refine isParamPeriod_iff.2
      ⟨Equiv.swap 0 1, isParamPeriodWith_iff_getElem.2 ⟨by omega, by decide, fun i hi ↦ ?_⟩⟩
    have hi2 : i = 0 ∨ i = 1 := by
      simp only [s, List.length_cons, List.length_nil] at hi
      omega
    rcases hi2 with rfl | rfl <;> simp [s]
  have hlen :
      (2 : ℤ) + (3 : ℤ) + (Nat.gcd 2 3 : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤
        (s.length : ℤ) := by
    rw [hcard]
    decide
  exact ⟨s, 2, 3, hcard, hp, hq, hlen, theorem_periodicity hp hq hlen⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_21912
