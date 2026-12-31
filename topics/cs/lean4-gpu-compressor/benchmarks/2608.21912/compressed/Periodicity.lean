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
public import Papers.arxiv_2608_21912.Preliminaries

import Mathlib.Data.Int.GCD
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Parameterized Periodicity Lemma

This module formalizes Section 3 (Theorem 1 and Lemma 7) together with the prior parameterized
periodicity bounds (Lemmas 4 and 5 of Section 2.4) of Rikuya Hamai, Yuto Nakashima, and
Shunsuke Inenaga, *The Parameterized Periodicity Lemma* (`arXiv:2608.21912`).

## Main results

* `Papers.arxiv_2608_21912.lemma_period_d`: Lemma 7 (`lem:period-d`), constructing for each
  `0 ≤ i < p - gcd p q` a permutation `h_i` depending only on `f, g, p, q, i` such that
  `s[i + d] = h_i (s[i])` for every string `s` with `p ∥_f s`, `q ∥_g s`, and `|s| ≥ p + q`.
* `Papers.arxiv_2608_21912.theorem_periodicity_binary`: Theorem 1 for binary strings (`σ = 2`,
  Section 3.1).
* `Papers.arxiv_2608_21912.theorem_periodicity_ge_three`: Theorem 1 for strings with at least
  three distinct letters (`σ ≥ 3`, Section 3.2).
* `Papers.arxiv_2608_21912.theorem_periodicity`: **Theorem 1** (`thm:periodicity`), the optimal
  Parameterized Periodicity Lemma: if `p ∥ s`, `q ∥ s`, and `|s| ≥ p + q + d * (σ - 3) + 1`, then
  `d ∥ s`, where `d = gcd p q` and `σ = |Σ_s|`.
* `Papers.arxiv_2608_21912.lemma_prev_p_perlem2`: Lemma 4 (`lem:prev-p-perlem2`, Lemma 5 of
  Ideguchi et al. 2023).
* `Papers.arxiv_2608_21912.lemma_prev_p_perlem3`: Lemma 5 (`lem:prev-p-perlem3`, Lemma 6 of
  Hamai et al. 2024).
-/

public section

namespace Papers.arxiv_2608_21912

section ArithmeticHelpers

private theorem coprime_div_gcd_div_gcd {p q : ℕ} (hp : 0 < p) :
    Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q) := by
  set d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hmul : d * Nat.gcd (p / d) (q / d) = d := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left p q),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
  exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hmul)

end ArithmeticHelpers

section BinaryCase

variable {α : Type*}

private def bitMul (u : ℕ) (κ : Bool) : Bool :=
  decide (u % 2 = 1) && κ

private theorem bitMul_zero (κ : Bool) : bitMul 0 κ = false := rfl

private theorem bitMul_add (u v : ℕ) (κ : Bool) :
    bitMul (u + v) κ = xor (bitMul u κ) (bitMul v κ) := by
  cases κ
  · simp [bitMul]
  · simp only [bitMul, Bool.and_true]
    have hcases : (u % 2 = 0 ∨ u % 2 = 1) ∧ (v % 2 = 0 ∨ v % 2 = 1) := by omega
    rcases hcases with ⟨hu | hu, hv | hv⟩
    · have hsum : (u + v) % 2 = 0 := by omega
      simp [hu, hv, hsum]
    · have hsum : (u + v) % 2 = 1 := by omega
      simp [hu, hv, hsum]
    · have hsum : (u + v) % 2 = 1 := by omega
      simp [hu, hv, hsum]
    · have hsum : (u + v) % 2 = 0 := by omega
      simp [hu, hv, hsum]

private theorem bitMul_xor_succ (u : ℕ) (κ : Bool) :
    xor (bitMul u κ) (bitMul (u + 1) κ) = κ := by
  rw [← bitMul_add]
  have hodd : (u + (u + 1)) % 2 = 1 := by omega
  simp [bitMul, hodd]

private def xorPerm (γ : Bool) : Equiv.Perm Bool where
  toFun a := xor a γ
  invFun a := xor a γ
  left_inv a := by cases a <;> cases γ <;> rfl
  right_inv a := by cases a <;> cases γ <;> rfl

private theorem perm_bool_eq_xorPerm (f : Equiv.Perm Bool) :
    ∃ γ : Bool, ∀ a : Bool, f a = xor a γ := by
  refine ⟨f false, fun a ↦ ?_⟩
  cases a
  · simp
  · have hne : f true ≠ f false := f.injective.ne (by decide)
    cases h0 : f false <;> cases h1 : f true <;> simp_all

private theorem xorPerm_comm (γ₁ γ₂ : Bool) :
    ((xorPerm γ₁ : Bool → Bool) ∘ xorPerm γ₂) = ((xorPerm γ₂ : Bool → Bool) ∘ xorPerm γ₁) := by
  funext a
  cases a <;> cases γ₁ <;> cases γ₂ <;> rfl

private theorem isParamPeriodWith_xorPerm_iterate {w : List Bool} {κ : Bool}
    (hw : ∀ (t : ℕ) (ht : t + 1 < w.length), w[t + 1]'ht = xor (w[t]'(by omega)) κ) :
    ∀ (k t : ℕ) (ht : t + k < w.length),
      w[t + k]'ht = xor (w[t]'(by omega)) (bitMul k κ) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simp [bitMul_zero]
  | succ k ih =>
    intro t ht
    have hstep := hw (t + k) (by omega)
    have hprev := ih t (by omega)
    have hidx : t + (k + 1) = t + k + 1 := by omega
    rw [show w[t + (k + 1)]'ht = w[t + k + 1]'(by omega) by simp [hidx], hstep, hprev,
      Bool.xor_assoc]
    have h1 : bitMul 1 κ = κ := by simp [bitMul]
    rw [bitMul_add, h1]

private theorem xor_eq_of_xor_eq (a b c d k : Bool)
    (h1 : xor a c = xor b d) (h2 : xor c d = k) : b = xor a k := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> simp_all

private theorem xor_cancel_left (a b c : Bool) (h : xor a b = xor a c) : b = c := by simp_all

private theorem xor_shift_period (a c d : Bool) :
    xor (xor a c) (xor d c) = xor a d := by
  cases a <;> cases c <;> cases d <;> rfl

private theorem binary_periodicity_bool {s : List Bool} {p q : ℕ}
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen : p + q - Nat.gcd p q + 1 ≤ s.length) :
    IsParamPeriod s (Nat.gcd p q) := by
  obtain ⟨f, hf⟩ := hp.exists_perm
  obtain ⟨g, hg⟩ := hq.exists_perm
  obtain ⟨αb, hα⟩ := perm_bool_eq_xorPerm f
  obtain ⟨βb, hβ⟩ := perm_bool_eq_xorPerm g
  set n := s.length
  set d := Nat.gcd p q
  set a := p / d
  set b := q / d
  have hp_pos : 1 ≤ p := hf.pos
  have hq_pos : 1 ≤ q := hg.pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hpa : a * d = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have hqb : b * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have hd_le_p : d ≤ p := Nat.gcd_le_left q hp_pos
  have ha_pos : 1 ≤ a := Nat.div_pos hd_le_p hd_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.gcd_le_right p hq_pos) hd_pos
  have hab_cop : Nat.gcd a b = 1 := coprime_div_gcd_div_gcd hp_pos
  have hn_bound : (a + b - 1) * d + 1 ≤ n := by
    have h1 : (a + b - 1) * d + d = (a + b) * d := by rw [← Nat.succ_mul]; congr 1; omega
    have h2 : (a + b) * d = p + q := by rw [Nat.add_mul, hpa, hqb]
    omega
  let m : ℕ → ℕ := fun r ↦ (n - 1 - r) / d + 1
  have hm_ge : ∀ r < d, a + b - 1 ≤ m r := fun r hr ↦ by
    have hmul : (a + b - 2) * d + d = (a + b - 1) * d := by rw [← Nat.succ_mul]; congr 1; omega
    have : a + b - 2 ≤ (n - 1 - r) / d := (Nat.le_div_iff_mul_le hd_pos).2 (by omega)
    dsimp only [m]; omega
  have hm0_ge : a + b ≤ m 0 := by
    have : a + b - 1 ≤ (n - 1 - 0) / d := (Nat.le_div_iff_mul_le hd_pos).2 (by omega)
    dsimp only [m]; omega
  have hidx_lt : ∀ r < d, ∀ t < m r, r + t * d < n := fun r hr t ht ↦ by
    have hmul :=
      (Nat.le_div_iff_mul_le hd_pos).1 (show t ≤ (n - 1 - r) / d by dsimp only [m] at ht; omega)
    have := hf.le_length; omega
  let sr : ℕ → List Bool := fun r ↦
    List.ofFn fun t : Fin (m r) ↦ if h : r + t.1 * d < n then s[r + t.1 * d]'h else false
  have hsr_len : ∀ r, (sr r).length = m r := fun r ↦ by simp only [sr, List.length_ofFn]
  have hsr_get : ∀ r (hr : r < d) (t : ℕ) (ht : t < m r),
      (sr r)[t]'(by rw [hsr_len]; exact ht) = s[r + t * d]'(hidx_lt r hr t ht) := fun r hr t ht ↦ by
    simp only [sr, List.getElem_ofFn, dite_eq_left (hidx_lt r hr t ht)]
  have hsr_per : ∀ {k per : ℕ} {γ : Bool} {fp : Equiv.Perm Bool},
      1 ≤ k → k ≤ a + b - 1 → k * d = per → IsParamPeriodWith s fp per →
      (∀ x, fp x = xor x γ) → ∀ r < d, IsParamPeriodWith (sr r) (xorPerm γ) k := by
    intro k per γ fp hk1 hkle hkd hfp hγ r hr
    have hmr := hm_ge r hr
    refine isParamPeriodWith_iff_getElem.2 ⟨hk1, by rw [hsr_len]; omega, fun t ht ↦ ?_⟩
    rw [hsr_len] at ht
    rw [hsr_get r hr t (by omega), hsr_get r hr (t + k) ht]
    have hadd : r + (t + k) * d = (r + t * d) + per := by rw [Nat.add_mul, hkd]; omega
    have hltp : (r + t * d) + per < n := hadd ▸ hidx_lt r hr (t + k) ht
    have hsh : xor (s[r + t * d]'(by omega)) γ = s[(r + t * d) + per]'hltp := by
      rw [← hγ, fact_paramPeriod_getElem hfp (by omega)]
    exact hsh.trans (by congr 1; exact hadd.symm)
  have hsr_a := hsr_per ha_pos (by omega) hpa hf hα
  have hsr_b := hsr_per hb_pos (by omega) hqb hg hβ
  have hs0_one : IsParamPeriod (sr 0) 1 := by
    rw [← hab_cop]
    exact lemma_prev_p_perlem1 (hsr_a 0 hd_pos) (hsr_b 0 hd_pos)
      (by rw [hsr_len]; exact hm0_ge) (xorPerm_comm αb βb)
  obtain ⟨h0, hh0⟩ := hs0_one.exists_perm
  obtain ⟨κ, hκ⟩ := perm_bool_eq_xorPerm h0
  have hs0_step : ∀ (t : ℕ) (ht : t + 1 < (sr 0).length),
      (sr 0)[t + 1]'ht = xor ((sr 0)[t]'(by omega)) κ := fun t ht ↦ by
    rw [← hκ, fact_paramPeriod_getElem hh0 (by omega)]
  have hbit : ∀ {k : ℕ} {γ : Bool}, k < m 0 → IsParamPeriodWith (sr 0) (xorPerm γ) k →
      γ = bitMul k κ := fun {k γ} hk hper ↦ by
    have hk' : 0 + k < (sr 0).length := by rw [hsr_len]; omega
    have h1 := isParamPeriodWith_xorPerm_iterate hs0_step k 0 hk'
    have h2 : (sr 0)[0 + k]'hk' = xor ((sr 0)[0]'(by omega)) γ :=
      (fact_paramPeriod_getElem hper (i := 0) (by rw [hsr_len]; omega)).symm
    exact xor_cancel_left _ _ _ (h2.symm.trans h1)
  have hα_eq : αb = bitMul a κ := hbit (by omega) (hsr_a 0 hd_pos)
  have hβ_eq : βb = bitMul b κ := hbit (by omega) (hsr_b 0 hd_pos)
  have hsr_step : ∀ r < d, ∀ (t : ℕ) (ht : t + 1 < m r),
      (sr r)[t + 1]'(by rw [hsr_len]; exact ht) =
        xor ((sr r)[t]'(by rw [hsr_len]; omega)) κ := by
    intro r hr
    let vr : List Bool :=
      List.ofFn fun t : Fin (m r) ↦ xor ((sr r)[t.1]'(by rw [hsr_len]; exact t.2)) (bitMul t.1 κ)
    have hvr_len : vr.length = m r := by simp only [vr, List.length_ofFn]
    have hvr_get : ∀ (t : ℕ) (ht : t < m r),
        vr[t]'(by rw [hvr_len]; exact ht) =
          xor ((sr r)[t]'(by rw [hsr_len]; exact ht)) (bitMul t κ) := fun t ht ↦ by
      simp only [vr, List.getElem_ofFn]
    have hmr := hm_ge r hr
    have hvr_per : ∀ {k : ℕ} {γ : Bool}, 1 ≤ k → k ≤ m r → γ = bitMul k κ →
        IsParamPeriodWith (sr r) (xorPerm γ) k → IsPeriod vr k := by
      intro k γ hk1 hkm hγ hper
      refine isPeriod_iff_getElem.2 ⟨hk1, by rw [hvr_len]; exact hkm, fun t ht ↦ ?_⟩
      rw [hvr_len] at ht
      rw [hvr_get t (by omega), hvr_get (t + k) ht]
      have hstep : (sr r)[t + k]'(by rw [hsr_len]; exact ht) =
          xor ((sr r)[t]'(by rw [hsr_len]; omega)) γ :=
        (fact_paramPeriod_getElem hper (i := t) (by rw [hsr_len]; omega)).symm
      rw [hstep, hγ, bitMul_add]; exact (xor_shift_period _ _ _).symm
    have hvr_1 : IsPeriod vr 1 := by
      rw [← hab_cop]
      exact lemma_periodicity (hvr_per ha_pos (by omega) hα_eq (hsr_a r hr))
        (hvr_per hb_pos (by omega) hβ_eq (hsr_b r hr)) (by rw [hvr_len, hab_cop]; exact hmr)
    intro t ht
    have hveq := (isPeriod_iff_getElem.1 hvr_1).2.2 t (by rw [hvr_len]; exact ht)
    rw [hvr_get t (by omega), hvr_get (t + 1) ht] at hveq
    exact xor_eq_of_xor_eq _ _ _ _ κ hveq (bitMul_xor_succ t κ)
  refine isParamPeriod_iff.2
    ⟨xorPerm κ, isParamPeriodWith_iff_getElem.2 ⟨hd_pos, hd_le_p.trans hf.le_length, fun i hi ↦ ?_⟩⟩
  set r := i % d; set t := i / d
  have hr : r < d := Nat.mod_lt i hd_pos
  have hir : r + t * d = i := by rw [Nat.mul_comm]; exact Nat.mod_add_div i d
  have hird : r + (t + 1) * d = i + d := by rw [Nat.succ_mul]; omega
  have ht1_lt : t + 1 < m r := by
    have := (Nat.le_div_iff_mul_le hd_pos).2 (show (t + 1) * d ≤ n - 1 - r by omega)
    dsimp only [m]; omega
  have hstep := hsr_step r hr t ht1_lt
  rw [hsr_get r hr (t + 1) ht1_lt, hsr_get r hr t (by omega)] at hstep
  simpa [xorPerm, hir, hird] using hstep.symm

/-- **Theorem 1 (binary case, Section 3.1)**:
if `s` contains exactly `2` distinct letters, `p ∥ s`, `q ∥ s`, and
`p + q - gcd p q + 1 ≤ s.length`, then `gcd p q ∥ s`. -/
theorem theorem_periodicity_binary {s : List α} {p q : ℕ}
    (hσ : (stringAlphabet s).ncard = 2)
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen : p + q - Nat.gcd p q + 1 ≤ s.length) :
    IsParamPeriod s (Nat.gcd p q) := by
  have : Finite (stringAlphabet s) := (finite_stringAlphabet s).to_subtype
  obtain ⟨e⟩ := Finite.card_eq.1 (show Nat.card (stringAlphabet s) = Nat.card Bool by
    simpa [Set.ncard_def, Nat.card_coe_set_eq] using hσ)
  let sb : List Bool :=
    List.ofFn fun i : Fin s.length ↦ e ⟨s[i.1]'i.2, getElem_mem_stringAlphabet i.2⟩
  have hsb_len : sb.length = s.length := by simp [sb]
  have transport : ∀ r, IsParamPeriod s r → IsParamPeriod sb r := fun r hr ↦ by
    obtain ⟨f₀, hf₀, _⟩ := fact_restrict_alphabet hr
    refine isParamPeriod_iff.2 ⟨e.symm.trans (f₀.trans e),
      isParamPeriodWith_iff_getElem.2 ⟨hr.pos, hsb_len.symm ▸ hr.le_length, fun i hi ↦ ?_⟩⟩
    rw [hsb_len] at hi
    simp only [sb, List.getElem_ofFn, Equiv.trans_apply, Equiv.symm_apply_apply]
    congr 1; exact Subtype.ext (hf₀ i hi)
  obtain ⟨hb, hhb⟩ := (binary_periodicity_bool (transport p hp) (transport q hq)
    (hsb_len.symm ▸ hlen)).exists_perm
  let h₀ : Equiv.Perm (stringAlphabet s) := e.trans (hb.trans e.symm)
  refine isParamPeriod_iff.2 ⟨combinePerm (stringAlphabet s) h₀ 1,
    isParamPeriodWith_iff_getElem.2 ⟨hhb.pos, hsb_len ▸ hhb.le_length, fun i hi ↦ ?_⟩⟩
  rw [combinePerm_apply_of_mem h₀ 1 (getElem_mem_stringAlphabet (by omega))]
  have hstep := fact_paramPeriod_getElem hhb (i := i) (by rw [hsb_len]; omega)
  simp only [sb, List.getElem_ofFn] at hstep
  have heq : h₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ =
      ⟨s[i + Nat.gcd p q]'hi, getElem_mem_stringAlphabet hi⟩ := by simp [h₀, hstep]
  exact congrArg Subtype.val heq

end BinaryCase

section GeneralCase

variable {α : Type*}

private def stepPos (p q i : ℕ) : ℕ → ℕ
  | 0 => i
  | t + 1 => (stepPos p q i t + q) % p

private def stepQuot (p q i : ℕ) (t : ℕ) : ℕ :=
  (stepPos p q i t + q) / p

private theorem stepPos_lt {p q i : ℕ} (hp : 0 < p) (hi : i < p) :
    ∀ t, stepPos p q i t < p := by
  intro t
  cases t with
  | zero => exact hi
  | succ t => exact Nat.mod_lt _ hp

private theorem stepPos_modEq (p q i : ℕ) :
    ∀ t, stepPos p q i t % p = (i + t * q) % p := by
  intro t
  induction t with
  | zero => simp [stepPos]
  | succ t ih =>
    change (stepPos p q i t + q) % p % p = (i + (t + 1) * q) % p
    rw [Nat.mod_mod, Nat.add_mod, ih, ← Nat.add_mod]
    have hidx : i + t * q + q = i + (t + 1) * q := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hidx]

private def stepPerm (f g : Equiv.Perm α) (p q i : ℕ) : ℕ → Equiv.Perm α
  | 0 => 1
  | t + 1 => (f⁻¹ ^ stepQuot p q i t * g) * stepPerm f g p q i t

private theorem stepPerm_apply_getElem {f g : Equiv.Perm α} {p q i : ℕ}
    (hp : 1 ≤ p) (hi : i < p) {s : List α}
    (hfp : IsParamPeriodWith s f p) (hgq : IsParamPeriodWith s g q)
    (hlen : p + q ≤ s.length) :
    ∀ t, (stepPerm f g p q i t) (s[i]'(by omega)) =
      s[stepPos p q i t]'(by have := stepPos_lt (q := q) hp hi t; omega) := by
  intro t; induction t with
  | zero => simp [stepPerm, stepPos]
  | succ t ih =>
    have hat_lt : stepPos p q i t < p := stepPos_lt hp hi t
    have hdiv_eq : stepPos p q i (t + 1) + stepQuot p q i t * p = stepPos p q i t + q := by
      change (stepPos p q i t + q) % p + ((stepPos p q i t + q) / p) * p = stepPos p q i t + q
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hf_iter : (f ^ stepQuot p q i t) (s[stepPos p q i (t + 1)]'(by omega)) =
        s[stepPos p q i t + q]'(by omega) := by
      simpa [hdiv_eq] using hfp.iterate_getElem (stepQuot p q i t) (i := stepPos p q i (t + 1))
        (by omega)
    change ((f⁻¹ ^ stepQuot p q i t * g) * stepPerm f g p q i t) (s[i]'(by omega)) = _
    rw [Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, fact_paramPeriod_getElem hgq (by omega),
      ← hf_iter, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- **Lemma 7** (`lem:period-d`, Section 3.2, generalized to omit the unused `p ≤ q` assumption):
given permutations `f`, `g` of `α`, `1 ≤ p`, any `q : ℕ` with `d = gcd p q`, and any
`0 ≤ i < p - d`, there exists a permutation `h` (depending only on `f, g, p, q, i`) such that
`s[i + d] = h (s[i])` for every string `s` satisfying `p ∥_f s`, `q ∥_g s`, and `p + q ≤ s.length`.
-/
theorem lemma_period_d (f g : Equiv.Perm α) {p q : ℕ} (hp : 1 ≤ p)
    (i : ℕ) (hi : i < p - Nat.gcd p q) :
    ∃ h : Equiv.Perm α, ∀ (s : List α),
      IsParamPeriodWith s f p → IsParamPeriodWith s g q → p + q ≤ s.length →
      ∀ (hi_s : i < s.length) (hid_s : i + Nat.gcd p q < s.length),
        s[i + Nat.gcd p q]'hid_s = h (s[i]'hi_s) := by
  set d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hn_gt_one : 1 < p / d := by
    have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd_dvd_p
    by_contra hle; have := Nat.mul_le_mul_left d (show p / d ≤ 1 by omega); omega
  obtain ⟨T, _, hTmod⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime (coprime_div_gcd_div_gcd hp).symm hn_gt_one
  have hTq_mod : T * q % p = d := by
    have hTq : T * q = d * ((q / d) * T) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right p q), Nat.mul_comm]
    rw [hTq, ← Nat.mul_div_cancel' hd_dvd_p, Nat.mul_mod_mul_left, hTmod, Nat.mul_one]
  have haT : stepPos p q i T = i + d := by
    have hmod : stepPos p q i T % p = (i + d) % p := by
      rw [stepPos_modEq, Nat.add_mod, hTq_mod, Nat.mod_add_mod]
    rwa [Nat.mod_eq_of_lt (stepPos_lt (q := q) hp (by omega) T),
      Nat.mod_eq_of_lt (by omega)] at hmod
  refine ⟨stepPerm f g p q i T, fun s hfp hgq hlen hi_s hid_s ↦ ?_⟩
  rw [stepPerm_apply_getElem (i := i) hp (by omega) hfp hgq hlen T]
  congr 1; exact haT.symm

private theorem theorem_periodicity_ge_three_le {s : List α} {p q : ℕ}
    (hσ : 3 ≤ (stringAlphabet s).ncard)
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen : p + q + Nat.gcd p q * ((stringAlphabet s).ncard - 3) + 1 ≤ s.length) :
    IsParamPeriod s (Nat.gcd p q) := by
  set σ := (stringAlphabet s).ncard
  set d := Nat.gcd p q
  by_cases hdvd : p ∣ q
  · have hdp : d = p := Nat.gcd_eq_left hdvd; rwa [hdp]
  obtain ⟨f₀, _, hf⟩ := fact_restrict_alphabet hp
  obtain ⟨g₀, _, hg⟩ := fact_restrict_alphabet hq
  set f : Equiv.Perm α := combinePerm (stringAlphabet s) f₀ 1
  set g : Equiv.Perm α := combinePerm (stringAlphabet s) g₀ 1
  have hp_pos : 1 ≤ p := hp.pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hd_lt_p : d < p := lt_of_le_of_ne (Nat.gcd_le_left q hp_pos)
    (fun h ↦ hdvd (h ▸ Nat.gcd_dvd_right p q))
  have hpd_ge : 2 ≤ p / d := by
    have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd_dvd_p
    by_contra hlt
    have : d * (p / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  set x := d * (σ - 3) + 1
  by_cases hcomm0 : ((f₀ : stringAlphabet s → stringAlphabet s) ∘ g₀) =
      ((g₀ : stringAlphabet s → stringAlphabet s) ∘ f₀)
  · have hmul0 : f₀ * g₀ = g₀ * f₀ := by
      ext u; exact congrArg Subtype.val (congrFun hcomm0 u)
    have hmul : f * g = g * f := by
      simp only [f, g, combinePerm_mul, hmul0]
    exact lemma_prev_p_perlem1 hf hg (by omega) (funext (DFunLike.congr_fun hmul))
  exfalso
  have take_pref : ∀ (l : List α) {u v : ℕ}, u ≤ v → l.take u <+: l.take v := fun l {u v} h ↦ by
    simpa [List.take_take, Nat.min_eq_left h] using List.take_prefix u (l.take v)
  let s₀ : List α := s.take x
  have hs₀_len : s₀.length = x := by rw [List.length_take]; omega
  have hs₀_comm : ∀ a ∈ stringAlphabet s₀, f (g a) = g (f a) := by
    intro a ha
    obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 ha)
    rw [hs₀_len] at hi_len
    rw [List.getElem_take, fact_paramPeriod_getElem hg (by omega),
      fact_paramPeriod_getElem hf (by omega), fact_paramPeriod_getElem hf (by omega),
      fact_paramPeriod_getElem hg (by omega)]
    congr 1; omega
  have : Finite (stringAlphabet s) := (finite_stringAlphabet s).to_subtype
  let S₀ : Set (stringAlphabet s) := {u | u.1 ∈ stringAlphabet s₀}
  have hS₀_card : S₀.ncard = (stringAlphabet s₀).ncard := by
    have himg : Subtype.val '' S₀ = stringAlphabet s₀ :=
      Set.ext fun a ↦ ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun ha ↦ ⟨⟨a, stringAlphabet_take_subset s x ha⟩,
        ha, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective S₀ Subtype.val_injective]
  have hS₀_comm : ∀ u ∈ S₀,
      ((f₀ : stringAlphabet s → stringAlphabet s) ∘ g₀) u =
        ((g₀ : stringAlphabet s → stringAlphabet s) ∘ f₀) u := fun u hu ↦ by
    ext
    have h1 : (f₀ (g₀ u) : α) = f (g u.1) := by
      simp only [f, g, combinePerm_apply_of_mem g₀ 1 u.2, combinePerm_apply_of_mem f₀ 1 (g₀ u).2]
    have h2 : (g₀ (f₀ u) : α) = g (f u.1) := by
      simp only [f, g, combinePerm_apply_of_mem f₀ 1 u.2, combinePerm_apply_of_mem g₀ 1 (f₀ u).2]
    exact h1.trans ((hs₀_comm u.1 hu).trans h2.symm)
  have hs₀_bound : (stringAlphabet s₀).ncard + 3 ≤ σ := by
    have hcard_sub : Nat.card (stringAlphabet s) = σ := by simp [σ, Set.ncard_def]
    rw [← hS₀_card, ← hcard_sub]
    exact ncard_le_sub_three_of_not_commute (by omega) hS₀_comm hcomm0
  have hs₀_pos : 1 ≤ (stringAlphabet s₀).ncard :=
    stringAlphabet_ncard_pos_of_length_pos (by omega)
  let si : ℕ → List α := fun i ↦ (s.drop (i * d)).take x
  let yi : ℕ → List α := fun i ↦ (s.drop (i * d)).take (x + d)
  have hpd_mul : (p / d - 2) * d + 2 * d = p := by
    have h1 : (p / d - 2 + 2) * d = p := by
      rw [Nat.sub_add_cancel hpd_ge, Nat.div_mul_cancel hd_dvd_p]
    rwa [Nat.add_mul] at h1
  have hid_bound : ∀ i ≤ p / d - 2, i * d < p - d := fun i hi ↦ by
    have := Nat.mul_le_mul_right d hi; omega
  have hsi_len : ∀ i ≤ p / d - 2, (si i).length = x := fun i hi ↦ by
    have := hid_bound i hi; simp only [si, List.length_take, List.length_drop]; omega
  have hyi_len : ∀ i ≤ p / d - 2, (yi i).length = x + d := fun i hi ↦ by
    have := hid_bound i hi; simp only [yi, List.length_take, List.length_drop]; omega
  have hyi_per : ∀ i ≤ p / d - 2, ∃ h : Equiv.Perm α, IsParamPeriodWith (yi i) h d := by
    intro i hi
    obtain ⟨h, hh⟩ := lemma_period_d f g hp_pos (i * d) (hid_bound i hi)
    refine ⟨h, isParamPeriodWith_iff_getElem.2 ⟨hd_pos, by rw [hyi_len i hi]; omega, fun b hb ↦ ?_⟩⟩
    rw [hyi_len i hi] at hb
    have hq_pos := hq.pos
    have hle : i * d ≤ (p / d - 2) * d := Nat.mul_le_mul_right d hi
    have hbound := hid_bound i hi
    have hyi_end : i * d + x + d ≤ x + p - d := by omega
    have hsb_len : p + q ≤ (s.drop b).length := by rw [List.length_drop]; omega
    have hstep := hh (s.drop b) (hf.drop (by omega)) (hg.drop (by omega)) hsb_len
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    simp only [yi, List.getElem_take, List.getElem_drop] at hstep ⊢
    have h1 : b + i * d = i * d + b := by omega
    have h2 : b + (i * d + d) = i * d + (b + d) := by omega
    simpa [d, h1, h2] using hstep.symm
  have hsi_card : ∀ i ≤ p / d - 2, (stringAlphabet (si i)).ncard = (stringAlphabet s₀).ncard := by
    intro i; induction i with
    | zero => intro _; simp [si, s₀]
    | succ i ih =>
      intro hi
      obtain ⟨h, hh⟩ := hyi_per i (by omega)
      have hmap : (si i).map h = si (i + 1) := by
        rw [List.ext_getElem_iff]
        refine ⟨by rw [List.length_map, hsi_len i (by omega), hsi_len (i + 1) hi], fun b hb1 _ ↦ ?_⟩
        rw [List.length_map, hsi_len i (by omega)] at hb1
        rw [List.getElem_map]
        have hstep := fact_paramPeriod_getElem hh (i := b) (by rw [hyi_len i (by omega)]; omega)
        simp only [si, yi, List.getElem_take, List.getElem_drop] at hstep ⊢
        have hidx : i * d + (b + d) = (i + 1) * d + b := by rw [Nat.succ_mul]; omega
        simpa [hidx] using hstep
      rw [← hmap, stringAlphabet_ncard_map_of_injective h.injective, ih (by omega)]
  have hyi_card : ∀ i ≤ p / d - 2, (stringAlphabet (yi i)).ncard = (stringAlphabet s₀).ncard := by
    intro i hi
    have hsub : si i <:+: yi i := (take_pref _ (Nat.le_add_right x d)).isInfix
    have hge : (stringAlphabet s₀).ncard ≤ (stringAlphabet (yi i)).ncard := by
      rw [← hsi_card i hi]
      exact Set.ncard_le_ncard (stringAlphabet_subset_of_infix hsub) (finite_stringAlphabet _)
    by_contra hne
    obtain ⟨_, hh⟩ := hyi_per i hi
    have hocc := lemma_substr_character_occ hh.isParamPeriod hsub
      (k := (stringAlphabet (si i)).ncard + 1) (by omega) (by rw [hsi_card i hi]; omega) (by
        rw [hsi_len i hi, Nat.add_sub_cancel, hsi_card i hi]
        have := Nat.mul_le_mul_left d (show (stringAlphabet s₀).ncard ≤ σ - 3 by omega); omega)
    omega
  have hyi_eq : ∀ i ≤ p / d - 2, stringAlphabet (yi i) = stringAlphabet s₀ := by
    intro i; induction i with
    | zero =>
      intro hi
      have hsub : stringAlphabet s₀ ⊆ stringAlphabet (yi 0) :=
        stringAlphabet_subset_of_infix (by simpa [s₀,
          yi] using (take_pref s (Nat.le_add_right x d)).isInfix)
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hyi_card 0 hi])
        (finite_stringAlphabet _)).symm
    | succ i ih =>
      intro hi
      have hdrop : (yi i).drop d = si (i + 1) := by
        simp only [yi, si, List.drop_take, List.drop_drop, show x + d - d = x by omega,
          show i * d + d = (i + 1) * d by rw [Nat.succ_mul]]
      have heq1 : stringAlphabet (si (i + 1)) = stringAlphabet (yi i) :=
        Set.eq_of_subset_of_ncard_le (hdrop ▸ stringAlphabet_drop_subset _ d)
          (by rw [hyi_card i (by omega), hsi_card (i + 1) hi]) (finite_stringAlphabet _)
      have heq2 : stringAlphabet (si (i + 1)) = stringAlphabet (yi (i + 1)) :=
        Set.eq_of_subset_of_ncard_le
          (stringAlphabet_subset_of_infix (take_pref _ (Nat.le_add_right x d)).isInfix)
          (by rw [hyi_card (i + 1) hi, hsi_card (i + 1) hi]) (finite_stringAlphabet _)
      rw [← heq2, heq1, ih (by omega)]
  have hprefix_mem : ∀ (t : ℕ) (ht : t < x + p - d), s[t]'(by omega) ∈ stringAlphabet s₀ := by
    intro t ht
    let i := min (t / d) (p / d - 2)
    have hi_le : i ≤ p / d - 2 := Nat.min_le_right _ _
    have hi_mul_le : i * d ≤ t :=
      (Nat.mul_le_mul_right d (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self t d)
    have ht_lt_end : t < i * d + (x + d) := by
      by_cases hcmp : t / d ≤ p / d - 2
      · rw [show i = t / d from Nat.min_eq_left hcmp]
        have hmod := Nat.mod_lt t hd_pos
        have hdiv := Nat.div_add_mod t d
        rw [Nat.mul_comm d (t / d)] at hdiv; omega
      · rw [show i = p / d - 2 from Nat.min_eq_right (by omega)]; omega
    rw [← hyi_eq i hi_le, mem_stringAlphabet_iff]
    have hmem := List.getElem_mem (show t - i * d < (yi i).length by rw [hyi_len i hi_le]; omega)
    simp only [yi, List.getElem_take, List.getElem_drop] at hmem
    simpa [show i * d + (t - i * d) = t by omega] using hmem
  let z : List α := s.take (x - d)
  have hz_len : z.length = x - d := by rw [List.length_take]; omega
  have hz_eq : stringAlphabet z = stringAlphabet s₀ := by
    obtain ⟨_, hh0⟩ := hyi_per 0 (Nat.zero_le _)
    have hge := lemma_substr_character_occ hh0.isParamPeriod
      (by simpa [z, yi] using (take_pref s (by omega : x - d ≤ x + d)).isInfix)
      (k := (stringAlphabet s₀).ncard) hs₀_pos (by rw [hyi_card 0 (Nat.zero_le _)]) (by
        rw [hz_len]
        have := Nat.mul_le_mul_left d (show (stringAlphabet s₀).ncard - 1 ≤ σ - 4 by omega)
        have h2 : d * (σ - 4) + d = d * (σ - 3) := by rw [← Nat.mul_succ]; congr 1; omega
        omega)
    exact Set.eq_of_subset_of_ncard_le
      (stringAlphabet_subset_of_infix (take_pref s (Nat.sub_le x d)).isInfix)
      hge (finite_stringAlphabet _)
  have hxd : d < x := by
    have : d * 1 ≤ d * (σ - 3) := Nat.mul_le_mul_left d (by omega); omega
  have hf_pres : ∀ a ∈ stringAlphabet s₀, f a ∈ stringAlphabet s₀ := by
    intro a ha
    obtain ⟨t, ht_len, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 (hz_eq.symm ▸ ha))
    rw [hz_len] at ht_len
    rw [List.getElem_take, fact_paramPeriod_getElem hf (by omega)]
    exact hprefix_mem (t + p) (by omega)
  have hall_mem : ∀ t, (ht : t < s.length) → s[t]'ht ∈ stringAlphabet s₀ := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases hpre : t < x + p - d
      · exact hprefix_mem t hpre
      · have hstep := fact_paramPeriod_getElem hf (i := t - p) (by omega)
        have hidx : t - p + p = t := by omega
        rw [← (by simpa [hidx] using hstep : f (s[t - p]'(by omega)) = s[t]'ht)]
        exact hf_pres _ (ih (t - p) (by omega) (by omega))
  have hall_sub : stringAlphabet s ⊆ stringAlphabet s₀ := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 ha)
    exact hall_mem t ht
  have := Set.ncard_le_ncard hall_sub (finite_stringAlphabet s₀)
  omega

/-- **Theorem 1 (general case, Section 3.2)**:
if `s` contains `σ ≥ 3` distinct letters, `p ∥ s`, `q ∥ s`, and
`p + q + gcd p q * (σ - 3) + 1 ≤ s.length`, then `gcd p q ∥ s`. -/
theorem theorem_periodicity_ge_three {s : List α} {p q : ℕ}
    (hσ : 3 ≤ (stringAlphabet s).ncard)
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen : p + q + Nat.gcd p q * ((stringAlphabet s).ncard - 3) + 1 ≤ s.length) :
    IsParamPeriod s (Nat.gcd p q) :=
  theorem_periodicity_ge_three_le hσ hp hq hlen

/-- **Theorem 1** (`thm:periodicity`, Section 3 — *The Parameterized Periodicity Lemma*):
let `s` be a string with parameterized periods `p` and `q`, let `d = gcd p q`, and let
`σ = (stringAlphabet s).ncard`. If `(p : ℤ) + q + d * (σ - 3) + 1 ≤ s.length`, then `d` is also a
parameterized period of `s`. -/
theorem theorem_periodicity {s : List α} {p q : ℕ}
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen :
      (p : ℤ) + (q : ℤ) + (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤
        (s.length : ℤ)) :
    IsParamPeriod s (Nat.gcd p q) := by
  have hs_pos : 0 < s.length := Nat.lt_of_lt_of_le hp.pos hp.le_length
  have hσ_pos : 1 ≤ (stringAlphabet s).ncard := stringAlphabet_ncard_pos_of_length_pos hs_pos
  have hd_pos : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.pos
  have hd_le : Nat.gcd p q ≤ s.length := (Nat.gcd_le_left q hp.pos).trans hp.le_length
  by_cases h1 : (stringAlphabet s).ncard = 1
  · exact isParamPeriod_of_stringAlphabet_ncard_eq_one h1 hd_pos hd_le
  · by_cases h2 : (stringAlphabet s).ncard = 2
    · apply theorem_periodicity_binary h2 hp hq
      rw [h2] at hlen
      omega
    · apply theorem_periodicity_ge_three (by omega) hp hq
      have h3 : 3 ≤ (stringAlphabet s).ncard := by omega
      have hcast : (((stringAlphabet s).ncard - 3 : ℕ) : ℤ) =
          ((stringAlphabet s).ncard : ℤ) - 3 := Int.ofNat_sub h3
      have hnat : ((p + q + Nat.gcd p q * ((stringAlphabet s).ncard - 3) + 1 : ℕ) : ℤ) ≤
          (s.length : ℤ) := by
        simp only [Int.natCast_add, Int.natCast_mul, hcast]
        exact hlen
      exact Int.ofNat_le.1 hnat

end GeneralCase

section PriorBounds

variable {α : Type*}

private theorem natCast_min (p q : ℕ) : ((min p q : ℕ) : ℤ) = min (p : ℤ) (q : ℤ) := by omega

/-- **Lemma 4** (`lem:prev-p-perlem2`, Lemma 5 of Ideguchi et al. 2023):
if `p ∥ s`, `q ∥ s`, and `p + q + min p q * (|Σ_s| - 1) ≤ s.length`, then `gcd p q ∥ s`. -/
theorem lemma_prev_p_perlem2 {s : List α} {p q : ℕ}
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen : p + q + min p q * ((stringAlphabet s).ncard - 1) ≤ s.length) :
    IsParamPeriod s (Nat.gcd p q) := by
  have hd_pos : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.pos
  have hd_le_min : Nat.gcd p q ≤ min p q :=
    le_min (Nat.gcd_le_left q hp.pos) (Nat.gcd_le_right p hq.pos)
  have hσ_pos : 1 ≤ (stringAlphabet s).ncard :=
    stringAlphabet_ncard_pos_of_length_pos (Nat.lt_of_lt_of_le hp.pos hp.le_length)
  apply theorem_periodicity hp hq
  have hmul : (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) ≤
      ((min p q : ℕ) : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hd_le_min) (by omega)
  have hlen_z : (p : ℤ) + q +
    ((min p q : ℕ) : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) ≤ s.length := by
    simpa only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hσ_pos,
      Int.natCast_one] using Int.ofNat_le.2 hlen
  have h2 : (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) -
      (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) = 2 * (Nat.gcd p q : ℤ) := by
    rw [← Int.mul_sub,
      show (((stringAlphabet s).ncard : ℤ) - 1) - (((stringAlphabet s).ncard : ℤ) - 3) = 2 by omega,
      Int.mul_comm]
  omega

/-- **Lemma 5** (`lem:prev-p-perlem3`, Lemma 6 of Hamai et al. 2024):
if `p ∥ s`, `q ∥ s`, and `p + q + min p q * (|Σ_s| - 2) ≤ s.length`, then `gcd p q ∥ s`. -/
theorem lemma_prev_p_perlem3 {s : List α} {p q : ℕ}
    (hp : IsParamPeriod s p) (hq : IsParamPeriod s q)
    (hlen :
      (p : ℤ) + (q : ℤ) + (min p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 2) ≤
        (s.length : ℤ)) :
    IsParamPeriod s (Nat.gcd p q) := by
  set d := Nat.gcd p q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q hp.pos
  by_cases hmin_eq : min p q = d
  · rcases le_total p q with hpq | hqp
    · rw [Nat.min_eq_left hpq] at hmin_eq; rwa [← hmin_eq]
    · rw [Nat.min_eq_right hqp] at hmin_eq; rwa [← hmin_eq]
  have hd_dvd_min : d ∣ min p q := by
    rcases le_total p q with hpq | hqp
    · rw [Nat.min_eq_left hpq]; exact Nat.gcd_dvd_left p q
    · rw [Nat.min_eq_right hqp]; exact Nat.gcd_dvd_right p q
  have h2d_le : 2 * d ≤ min p q := by
    rcases hd_dvd_min with ⟨c, hc⟩
    have hc2 : 2 ≤ c := by
      by_contra hlt
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · have : 0 < min p q := Nat.lt_min.2 ⟨hp.pos, hq.pos⟩; omega
      · exact hmin_eq (by simpa using hc)
    rw [hc, Nat.mul_comm]; exact Nat.mul_le_mul_left d hc2
  have hσ_pos : 1 ≤ (stringAlphabet s).ncard :=
    stringAlphabet_ncard_pos_of_length_pos (Nat.lt_of_lt_of_le hp.pos hp.le_length)
  by_cases h1 : (stringAlphabet s).ncard = 1
  · exact isParamPeriod_of_stringAlphabet_ncard_eq_one h1 hd_pos
      ((Nat.gcd_le_left q hp.pos).trans hp.le_length)
  apply theorem_periodicity hp hq
  have h2d_z : 2 * (d : ℤ) ≤ ((min p q : ℕ) : ℤ) := by omega
  have hmul : (2 * (d : ℤ)) * (((stringAlphabet s).ncard : ℤ) - 2) ≤
      ((min p q : ℕ) : ℤ) * (((stringAlphabet s).ncard : ℤ) - 2) :=
    Int.mul_le_mul_of_nonneg_right h2d_z (by omega)
  have hid : (2 * (d : ℤ)) * (((stringAlphabet s).ncard : ℤ) - 2) -
      (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) =
      (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) := by
    rw [Int.mul_assoc, Int.mul_left_comm 2 (d : ℤ), ← Int.mul_sub]; congr 1; omega
  have hpos : (1 : ℤ) ≤ (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) :=
    Int.mul_le_mul (Int.ofNat_le.2 hd_pos)
      (show (1 : ℤ) ≤ ((stringAlphabet s).ncard : ℤ) - 1 by omega) (by omega) (by omega)
  change (p : ℤ) + q + (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤ s.length
  rw [← natCast_min] at hlen
  omega

end PriorBounds

end Papers.arxiv_2608_21912
