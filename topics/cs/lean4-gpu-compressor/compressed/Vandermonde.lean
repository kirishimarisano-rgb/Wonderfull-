module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshen Chua, "Quadratic Reciprocity via
   Vandermonde Matrix", arXiv:2610.35990 (v1), https://arxiv.org/abs/2610.35990v1, DOI:
   https://doi.org/10.1080/00029890.2025.2600902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Vandermonde Matrix at Roots of Unity

Formalizes Section 2 of Hongshen Chua,
*Quadratic Reciprocity via Vandermonde Matrix* (`arXiv:2610.35990v1`), defining the
$p \times p$ Vandermonde matrix $V = V(\zeta^1, \zeta^2, \ldots, \zeta^p)$ at primitive $p$-th
roots of unity, computing the entries of $V^T V$, proving
$\det(V)^2 = (-1)^{(p - 1)/2} p^p$, and relating $\det(V)^2$ to the pairwise root-difference
product defining the discriminant of $X^p - 1$.

## Main declarations

- `Papers.arxiv_2610_35990.zeta`: the principal $p$-th root of unity $e^{2\pi i / p}$.
- `Papers.arxiv_2610_35990.vandermondeRoots`: the Vandermonde matrix
  $V(\zeta^1, \zeta^2, \ldots, \zeta^p)$.
- `Papers.arxiv_2610_35990.transpose_mul_vandermondeRoots_apply`: entrywise evaluation of
  $V^T V$.
- `Papers.arxiv_2610_35990.det_vandermondeRoots_sq`: proof of
  $\det(V)^2 = (-1)^{(p - 1)/2} p^p$.
- `Papers.arxiv_2610_35990.det_vandermondeRoots_sq_eq_prod_ne`: identity expressing
  $\det(V)^2$ as $(-1)^{p(p - 1)/2} \prod_{i \neq j} (\zeta^{j + 1} - \zeta^{i + 1})$,
  matching the discriminant of $X^p - 1$.

## Source correspondence

- `\label{Section: Vandermonde matrix}` (lines 54–68): `zeta`, `vandermondeRoots`.
- `\label{Lemma: Determinant}` (lines 69–90): `transpose_mul_vandermondeRoots_apply`,
  `antiDiagReflect`, `sign_antiDiagReflect`, `det_vandermondeRoots_sq`,
  `det_vandermondeRoots_zeta_sq`.
- Remark on discriminant of $X^p - 1$ (lines 92–94): `det_vandermondeRoots_sq_eq_prod_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_35990

open Complex Finset Matrix

/-- The principal complex $p$-th root of unity $\zeta = e^{2\pi i / p}$. -/
@[expose] noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

/-- Unfolding lemma for `zeta`. -/
lemma zeta_def (p : ℕ) : zeta p = Complex.exp (2 * Real.pi * Complex.I / p) := rfl

/-- For every nonzero natural number $p$, `zeta p` is a primitive $p$-th root of unity in
$\mathbb{C}$. -/
theorem isPrimitiveRoot_zeta {p : ℕ} (hp : p ≠ 0) : IsPrimitiveRoot (zeta p) p :=
  Complex.isPrimitiveRoot_exp p hp

/-- The $p \times p$ Vandermonde matrix $V(\zeta^1, \zeta^2, \ldots, \zeta^p)$ whose $(i, j)$-th
entry (for $0$-indexed $i, j \in \mathrm{Fin} p$) is $(\zeta^{i + 1})^j$. -/
@[expose] def vandermondeRoots (p : ℕ) (ζ : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.vandermonde fun i : Fin p ↦ ζ ^ (i.1 + 1)

/-- Unfolding lemma for `vandermondeRoots`. -/
lemma vandermondeRoots_def (p : ℕ) (ζ : ℂ) :
    vandermondeRoots p ζ = Matrix.vandermonde fun i : Fin p ↦ ζ ^ (i.1 + 1) := rfl

@[simp]
lemma vandermondeRoots_apply (p : ℕ) (ζ : ℂ) (i j : Fin p) :
    vandermondeRoots p ζ i j = (ζ ^ (i.1 + 1)) ^ j.1 := rfl

private lemma sum_range_pow_succ_eq {w : ℂ} {p : ℕ} (hw : w ^ p = 1) :
    ∑ k ∈ Finset.range p, w ^ (k + 1) = ∑ k ∈ Finset.range p, w ^ k := by
  have h1 : ∑ k ∈ Finset.range (p + 1), w ^ k = 1 + ∑ k ∈ Finset.range p, w ^ (k + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  have h2 : ∑ k ∈ Finset.range (p + 1), w ^ k = ∑ k ∈ Finset.range p, w ^ k + 1 := by
    rw [Finset.sum_range_succ, hw]
  linear_combination h2 - h1

/-- For a primitive $p$-th root of unity $\zeta$, the $(i, j)$-th entry of $V^T V$ is $p$ when
$p \mid i + j$ and $0$ otherwise. -/
theorem transpose_mul_vandermondeRoots_apply {p : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (i j : Fin p) :
    ((vandermondeRoots p ζ)ᵀ * vandermondeRoots p ζ) i j =
      if p ∣ i.1 + j.1 then (p : ℂ) else 0 :=
  by
    let w := ζ ^ (i.1 + j.1)
    have hwp : w ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hsum : ((vandermondeRoots p ζ)ᵀ * vandermondeRoots p ζ) i j =
      ∑ k ∈ Finset.range p, w ^ k :=
      by
        rw [Matrix.mul_apply, ← sum_range_pow_succ_eq hwp, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp only [Matrix.transpose_apply, vandermondeRoots_apply]
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
          ring
    rw [hsum]
    split_ifs with hdvd
    · have hw1 : w = 1 := (hζ.pow_eq_one_iff_dvd (i.1 + j.1)).2 hdvd
      simp [hw1]
    · have hw1 : w ≠ 1 := fun h ↦ hdvd ((hζ.pow_eq_one_iff_dvd (i.1 + j.1)).1 h)
      have hgeom : (∑ k ∈ Finset.range p, w ^ k) * (w - 1) = 0 := by
        rw [geom_sum_mul, hwp, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw1)

/-- The permutation of $\mathrm{Fin} p$ fixing $0$ and sending $i \neq 0$ to $p - i$, which
permutes the rows of $\mathrm{diag}(p, \ldots, p)$ to produce $V^T V$. -/
@[expose] def antiDiagReflect (p : ℕ) [NeZero p] : Equiv.Perm (Fin p) where
  toFun i := if h : i = 0 then 0 else ⟨p - i.1, by
    have : i.1 ≠ 0 := Fin.val_ne_of_ne h
    omega⟩
  invFun i := if h : i = 0 then 0 else ⟨p - i.1, by
    have : i.1 ≠ 0 := Fin.val_ne_of_ne h
    omega⟩
  left_inv i := by
    dsimp
    by_cases h1 : i = 0
    · simp [h1]
    · have hi0 : i.1 ≠ 0 := Fin.val_ne_of_ne h1
      have hne : (⟨p - i.1, by omega⟩ : Fin p) ≠ 0 := by
        intro h
        have hv : p - i.1 = 0 := congrArg Fin.val h
        omega
      simp only [h1, ↓reduceDIte, hne, Fin.ext_iff]
      omega
  right_inv i := by
    dsimp
    by_cases h1 : i = 0
    · simp [h1]
    · have hi0 : i.1 ≠ 0 := Fin.val_ne_of_ne h1
      have hne : (⟨p - i.1, by omega⟩ : Fin p) ≠ 0 := by
        intro h
        have hv : p - i.1 = 0 := congrArg Fin.val h
        omega
      simp only [h1, ↓reduceDIte, hne, Fin.ext_iff]
      omega

lemma antiDiagReflect_apply_zero {p : ℕ} [NeZero p] : antiDiagReflect p 0 = 0 := rfl

lemma antiDiagReflect_apply_of_ne_zero {p : ℕ} [NeZero p] {i : Fin p} (hi : i ≠ 0) :
    (antiDiagReflect p i : ℕ) = p - i.1 := by simp [antiDiagReflect, hi]

private lemma sum_Ico_one_sub (p : ℕ) :
    ∑ i ∈ Finset.Ico 1 p, (p - 1 - i) = (p - 1) * (p - 2) / 2 := by
  induction p with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hrewrite : ∑ x ∈ Finset.Ico 1 (m + 1), (m + 1 - x) =
        ∑ x ∈ Finset.Ico 1 (m + 1), (m - x + 1) :=
        Finset.sum_congr rfl fun x hx => by rw [Finset.mem_Ico] at hx; omega
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
        ih]
      cases m with
      | zero => simp
      | succ r =>
        have hsub : r + 1 + 1 = r + 2 := by omega
        have hr0 : r + 2 - 1 = r + 1 := by omega
        have hr1 : r + 2 - 2 = r := by omega
        have hr2 : r + 2 + 1 - 2 = r + 1 := by omega
        rw [hsub, hr0, hr1, hr2]
        have hquad : (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1) := by ring
        omega

/-- For odd $p$, `antiDiagReflect p` is a product of $(p - 1) / 2$ disjoint transpositions and
hence has signature $(-1)^{(p - 1) / 2}$. -/
theorem sign_antiDiagReflect {p : ℕ} (hp : Odd p) :
    (@antiDiagReflect p ⟨hp.pos.ne'⟩).sign = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hzero :
      ∏ j ∈ Finset.Ioi (0 : Fin p),
        (if antiDiagReflect p 0 < antiDiagReflect p j then (1 : ℤˣ) else -1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    have hj0 : j ≠ 0 := ne_of_gt hj
    split_ifs with hlt
    · rfl
    · exfalso
      apply hlt
      rw [Fin.lt_def, antiDiagReflect_apply_zero, antiDiagReflect_apply_of_ne_zero hj0]
      simp only [Fin.val_zero]
      omega
  have hpos : ∀ i ∈ Finset.univ.erase 0, ∏ j ∈ Finset.Ioi i,
    (if antiDiagReflect p i < antiDiagReflect p j then 1 else -1) =
      (-1 : ℤˣ) ^ (Finset.Ioi i).card := by
    intros i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.pos_iff_ne_zero.mpr hi0) hj)
    split_ifs with hlt
    · exfalso
      rw [Fin.lt_def, antiDiagReflect_apply_of_ne_zero hi0,
        antiDiagReflect_apply_of_ne_zero hj0] at hlt
      omega
    · rfl
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin p)), hzero, one_mul,
    Finset.prod_congr rfl hpos, Finset.prod_pow_eq_pow_sum]
  have hsum_cards :
      ∑ i ∈ Finset.univ.erase (0 : Fin p), (Finset.Ioi i).card = (p - 1) * (p - 2) / 2 := by
    have hcard_eq :
        ∑ i ∈ Finset.univ.erase (0 : Fin p), (Finset.Ioi i).card =
          ∑ i ∈ Finset.Ico 1 p, (p - 1 - i) := by
      refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i hi
        have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
        rw [Finset.mem_Ico]
        exact ⟨Fin.pos_iff_ne_zero.mpr hi0, i.2⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro b hb
        rw [Finset.mem_Ico] at hb
        refine ⟨⟨b, hb.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ by simp [Fin.ext_iff] at h; omega,
          Finset.mem_univ _⟩, rfl⟩
      · intro i _
        rw [Fin.card_Ioi]
    rw [hcard_eq, sum_Ico_one_sub]
  rw [hsum_cards]
  obtain ⟨k, rfl⟩ := hp
  have h1 : (2 * k + 1 - 1) * (2 * k + 1 - 2) / 2 = (2 * k - 1) * k := by
    cases k with
    | zero => simp
    | succ m =>
      have ha : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
      have hb : 2 * (m + 1) + 1 - 2 = 2 * (m + 1) - 1 := by omega
      rw [ha, hb]
      have hcomm : 2 * (m + 1) * (2 * (m + 1) - 1) = (2 * (m + 1) - 1) * (m + 1) * 2 := by ring
      rw [hcomm, Nat.mul_div_cancel _ (by omega)]
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [h1, h2, pow_mul]
  cases k with
  | zero => simp
  | succ m =>
    have hodd : Odd (2 * (m + 1) - 1) := ⟨m, by omega⟩
    rw [hodd.neg_one_pow]

/-- Lemma: For an odd natural number $p$ and any primitive $p$-th
root of unity $\zeta \in \mathbb{C}$, the Vandermonde matrix $V = V(\zeta^1, \ldots, \zeta^p)$
satisfies $\det(V)^2 = (-1)^{(p - 1)/2} p^p$. -/
theorem det_vandermondeRoots_sq {p : ℕ} (hp : Odd p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    (vandermondeRoots p ζ).det ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) ^ p := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hmat : (vandermondeRoots p ζ)ᵀ * vandermondeRoots p ζ =
    (Matrix.diagonal fun _ : Fin p ↦ (p : ℂ)).submatrix (antiDiagReflect p) id := by
    ext i j
    rw [transpose_mul_vandermondeRoots_apply hζ, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply]
    have hiff : p ∣ i.1 + j.1 ↔ antiDiagReflect p i = j := by
          by_cases hi : i = 0
          · subst hi
            rw [antiDiagReflect_apply_zero]
            simp only [Fin.val_zero, zero_add]
            constructor
            · intro hdvd
              exact (Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd j.2)).symm
            · intro hj
              subst hj
              exact dvd_zero p
          · have hval : (antiDiagReflect p i : ℕ) = p - i.1 := antiDiagReflect_apply_of_ne_zero hi
            have hi0 : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hi
            constructor
            · intro hdvd
              ext
              rw [hval]
              obtain ⟨c, hc⟩ := hdvd
              have hc1 : c = 1 := by nlinarith [i.2, j.2]
              subst hc1
              omega
            · intro hj
              rw [← hj, hval]
              exact ⟨1, by omega⟩
    by_cases h : p ∣ i.1 + j.1
    · simp only [h, hiff.mp h]
    · have h2 : antiDiagReflect p i ≠ j := fun heq ↦ h (hiff.mpr heq)
      simp only [h, h2]
  calc
    (vandermondeRoots p ζ).det ^ 2 = ((vandermondeRoots p ζ)ᵀ * vandermondeRoots p ζ).det := by
      rw [sq, Matrix.det_mul, Matrix.det_transpose]
    _ = ((Matrix.diagonal fun _ : Fin p ↦ (p : ℂ)).submatrix (antiDiagReflect p) id).det := by
      rw [hmat]
    _ = ((antiDiagReflect p).sign : ℂ) * (Matrix.diagonal fun _ : Fin p ↦ (p : ℂ)).det := by
      rw [Matrix.det_permute]
    _ = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) ^ p := by
      rw [sign_antiDiagReflect hp, Matrix.det_diagonal]
      simp

/-- Specialization of `det_vandermondeRoots_sq` to an odd prime $p$ and the principal $p$-th root
of unity $\zeta = e^{2\pi i / p}$. -/
theorem det_vandermondeRoots_zeta_sq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (vandermondeRoots p (zeta p)).det ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) ^ p :=
  det_vandermondeRoots_sq (hp.odd_of_ne_two hp2) (isPrimitiveRoot_zeta hp.ne_zero)

/-- Remark on the discriminant of $X^p - 1$: $\det(V)^2$ equals $(-1)^{p(p - 1)/2}$ times the
product of all ordered pairwise differences $\zeta^{j + 1} - \zeta^{i + 1}$ ($i \neq j$), which
is the discriminant of $X^p - 1 = \prod_{k = 1}^p (X - \zeta^k)$. -/
theorem det_vandermondeRoots_sq_eq_prod_ne (p : ℕ) (ζ : ℂ) :
    (vandermondeRoots p ζ).det ^ 2 =
      (-1 : ℂ) ^ (p * (p - 1) / 2) *
        ∏ i : Fin p, ∏ j ∈ Finset.univ.erase i, (ζ ^ (j.1 + 1) - ζ ^ (i.1 + 1)) := by
  let v : Fin p → ℂ := fun i ↦ ζ ^ (i.1 + 1)
  have hdet : (vandermondeRoots p ζ).det = ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    rw [vandermondeRoots_def, Matrix.det_vandermonde]
  rw [hdet]
  have hsplit :
      ∏ i : Fin p, ∏ j ∈ Finset.univ.erase i, (v j - v i) =
        (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (v j - v i)) *
          (∏ i : Fin p, ∏ j ∈ Finset.Iio i, (v j - v i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      exact ne_iff_gt_or_lt
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact lt_asymm (Finset.mem_Ioi.1 hj1) (Finset.mem_Iio.1 hj2)
    rw [hunion, Finset.prod_union hdisj]
  have hswap :
      ∏ i : Fin p, ∏ j ∈ Finset.Iio i, (v j - v i) =
        (-1 : ℂ) ^ (p * (p - 1) / 2) * ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    have hflip :
        ∏ i : Fin p, ∏ j ∈ Finset.Iio i, (v j - v i) =
          ∏ i : Fin p, ∏ j ∈ Finset.Iio i, (-(1 : ℂ) * (v i - v j)) := by
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hflip]
    simp only [Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum]
    have hcards : ∑ i : Fin p, (Finset.Iio i).card = p * (p - 1) / 2 := by
      simp only [Fin.card_Iio, Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x), Finset.sum_range_id p]
    rw [hcards]
    congr 1
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
        Finset.mem_Ioi, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      cases x₁
      cases x₂
      cases h
      rfl
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
        Finset.mem_Iio, true_and] at hy ⊢
      exact ⟨⟨y.2, y.1⟩, hy, rfl⟩
    · intro _ _
      rfl
  rw [hsplit, hswap]
  have hneg_sq : (-1 : ℂ) ^ (p * (p - 1) / 2) * (-1 : ℂ) ^ (p * (p - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  grind

end Papers.arxiv_2610_35990
