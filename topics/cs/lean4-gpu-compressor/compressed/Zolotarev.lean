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

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2610_35990.Vandermonde

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Zolotarev's Lemma and Power-Map Action on $\det(V)$

Formalizes Section 3 of Hongshen Chua,
*Quadratic Reciprocity via Vandermonde Matrix* (`arXiv:2610.35990v1`): the product expansion of
$\det(V)$, the sign identity $\det(\sigma(V)) = \mathrm{sgn}(\tau_q)\det(V)$ under the
$q$-th power map $\sigma : \zeta \mapsto \zeta^q$, and Zolotarev's lemma
$\left(\frac{a}{p}\right) = \mathrm{sgn}(\tau_a)$.

## Main declarations

- `Papers.arxiv_2610_35990.det_vandermondeRoots_eq_prod`: Vandermonde product expansion
  $\det(V) = \prod_{i < j} (\zeta^{j + 1} - \zeta^{i + 1})$.
- `Papers.arxiv_2610_35990.mulUnitsPerm`: left multiplication $\tau_a : x \mapsto ax$ on
  $(\mathbb{Z}/p\mathbb{Z})^\times$.
- `Papers.arxiv_2610_35990.inversionCount`: inversion count $\mu$ of a permutation of
  $\mathrm{Fin} p$.
- `Papers.arxiv_2610_35990.det_vandermondeRoots_pow`: Equation showing
  $\det(V(\zeta^q, \ldots, \zeta^{pq})) = \mathrm{sgn}(\tau_q) \det(V)$.
- `Papers.arxiv_2610_35990.zolotarev_lemma`: Zolotarev's lemma
  proving $\left(\frac{a}{p}\right) = \mathrm{sgn}(\tau_a)$ via a primitive root cycle.

## Source correspondence

- Vandermonde product formula (lines 98–101): `det_vandermondeRoots_eq_prod`.
- Inversion count and Equation (lines 103–111): `rowToZMod`,
  `mulUnitsPerm`, `mulZModPerm`, `mulFinPerm`, `inversionCount`, `sign_eq_neg_one_pow_inversions`,
  `det_vandermondeRoots_pow`, `det_vandermondeRoots_pow_eq_neg_one_pow_inversions`.
- Zolotarev's lemma (`\label{Lemma: Zolotarev}`, lines 112–127): `zolotarev_lemma`,
  `zolotarev_lemma_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_35990

open Finset Matrix

/-- Vandermonde product expansion of $\det(V(\zeta^1, \ldots, \zeta^p))$. -/
theorem det_vandermondeRoots_eq_prod (p : ℕ) (ζ : ℂ) :
    (vandermondeRoots p ζ).det =
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (ζ ^ (j.1 + 1) - ζ ^ (i.1 + 1)) :=
  by rw [vandermondeRoots_def, det_vandermonde]

/-- Left multiplication $\tau_a : x \mapsto a x$ as a permutation of
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
@[expose] def mulUnitsPerm (p : ℕ) (a : (ZMod p)ˣ) : Equiv.Perm (ZMod p)ˣ :=
  Equiv.mulLeft a

lemma mulUnitsPerm_def (p : ℕ) (a : (ZMod p)ˣ) : mulUnitsPerm p a = Equiv.mulLeft a := rfl

@[simp]
lemma mulUnitsPerm_apply (p : ℕ) (a x : (ZMod p)ˣ) : mulUnitsPerm p a x = a * x := rfl

/-- Left multiplication $x \mapsto a x$ as a permutation of $\mathbb{Z}/p\mathbb{Z}$. -/
@[expose] def mulZModPerm (p : ℕ) (a : (ZMod p)ˣ) : Equiv.Perm (ZMod p) :=
  Units.mulLeft a

lemma mulZModPerm_def (p : ℕ) (a : (ZMod p)ˣ) : mulZModPerm p a = Units.mulLeft a := rfl

@[simp]
lemma mulZModPerm_apply (p : ℕ) (a : (ZMod p)ˣ) (x : ZMod p) :
    mulZModPerm p a x = (a : ZMod p) * x := rfl

/-- Bijection between row indices $i \in \mathrm{Fin} p$ and residue classes
$i + 1 \in \mathbb{Z}/p\mathbb{Z}$. -/
@[expose] def rowToZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := ((i.1 + 1 : ℕ) : ZMod p)
  invFun x := ⟨(x - 1).val, ZMod.val_lt (x - 1)⟩
  left_inv i := by
    ext
    dsimp
    have hsub : ((i.1 + 1 : ℕ) : ZMod p) - 1 = (i.1 : ZMod p) := by
      push_cast
      ring
    rw [hsub, ZMod.val_natCast_of_lt i.2]
  right_inv x := by
    push_cast
    rw [ZMod.natCast_zmod_val, sub_add_cancel]

lemma rowToZMod_apply (p : ℕ) [NeZero p] (i : Fin p) :
    rowToZMod p i = ((i.1 + 1 : ℕ) : ZMod p) := rfl

/-- The permutation on row indices $\mathrm{Fin} p$ induced by multiplication by
$a \in (\mathbb{Z}/p\mathbb{Z})^\times$ on the exponents $1, 2, \ldots, p$ modulo $p$. -/
@[expose] def mulFinPerm (p : ℕ) [NeZero p] (a : (ZMod p)ˣ) : Equiv.Perm (Fin p) :=
  (rowToZMod p).trans ((mulZModPerm p a).trans (rowToZMod p).symm)

lemma rowToZMod_mulFinPerm (p : ℕ) [NeZero p] (a : (ZMod p)ˣ) (i : Fin p) :
    rowToZMod p (mulFinPerm p a i) = (a : ZMod p) * rowToZMod p i := by
  simp [mulFinPerm]

/-- Number of inversions $\mu$ of a permutation $\sigma$ of $\mathrm{Fin} p$. -/
@[expose] def inversionCount {p : ℕ} (σ : Equiv.Perm (Fin p)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin p × Fin p ↦ ij.1 < ij.2 ∧ σ ij.2 < σ ij.1).card

/-- The signature of a permutation $\sigma$ of $\mathrm{Fin} p$ equals $(-1)^\mu$, where
$\mu$ is the number of inversions of $\sigma$. -/
theorem sign_eq_neg_one_pow_inversions {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    σ.sign = (-1 : ℤˣ) ^ inversionCount σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hsigma : (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)) =
    ∏ x ∈ Finset.univ.sigma fun i : Fin p ↦ Finset.Ioi i,
      (if σ x.1 < σ x.2 then (1 : ℤˣ) else -1) :=
    (Finset.prod_sigma Finset.univ (fun i : Fin p ↦ Finset.Ioi i) (fun x : Σ _ : Fin p, Fin p ↦
      if σ x.1 < σ x.2 then (1 : ℤˣ) else -1)).symm
  rw [hsigma]
  have hprod : ∏ x ∈ Finset.univ.sigma fun i : Fin p ↦ Finset.Ioi i,
    (if σ x.1 < σ x.2 then (1 : ℤˣ) else -1) =
      ∏ x ∈ Finset.univ.sigma fun i : Fin p ↦ Finset.Ioi i,
        (if σ x.2 < σ x.1 then (-1 : ℤˣ) else 1) :=
    Finset.prod_congr rfl fun x hx => by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      have hne : σ x.1 ≠ σ x.2 := fun h => ne_of_lt hx (σ.injective h)
      by_cases hlt : σ x.1 < σ x.2
      · have hngt : ¬ σ x.2 < σ x.1 := lt_asymm hlt
        simp only [hlt, reduceIte, hngt]
      · have hgt : σ x.2 < σ x.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp only [hlt, reduceIte, hgt]
  rw [hprod, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  rw [inversionCount]
  refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_Ioi, true_and] at*
    exact ⟨hx.1, hx.2⟩
  · intro x₁ _ x₂ _ h
    cases x₁
    cases x₂
    cases h
    rfl
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hy
    refine ⟨⟨y.1, y.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
    exact ⟨hy.1, hy.2⟩

/-- For prime $p$, extending multiplication by $a \in (\mathbb{Z}/p\mathbb{Z})^\times$ by fixing
$0 \in \mathbb{Z}/p\mathbb{Z}$ preserves permutation signature. -/
theorem sign_mulZModPerm_eq_sign_mulUnitsPerm {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    (mulZModPerm p a).sign = (mulUnitsPerm p a).sign := by
  classical
  let e : (ZMod p)ˣ ≃ {x : ZMod p // x ≠ 0} :=
    { toFun := fun u ↦ ⟨u.1, u.ne_zero⟩
      invFun := fun x ↦ Units.mk0 x.1 x.2
      left_inv := fun u ↦ Units.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  have hext : mulZModPerm p a = (mulUnitsPerm p a).extendDomain e := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [Equiv.Perm.extendDomain_apply_not_subtype]
    · calc
        mulZModPerm p a x
          = ((mulUnitsPerm p a (Units.mk0 x hx) : (ZMod p)ˣ) : ZMod p) := rfl
        _ = e (mulUnitsPerm p a (Units.mk0 x hx)) := rfl
        _ = ((mulUnitsPerm p a).extendDomain e) (e (Units.mk0 x hx)) := by
              rw [Equiv.Perm.extendDomain_apply_image]
        _ = ((mulUnitsPerm p a).extendDomain e) x := rfl
  rw [hext, Equiv.Perm.sign_extendDomain]

theorem sign_mulFinPerm_eq_sign_mulUnitsPerm {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    (mulFinPerm p a).sign = (mulUnitsPerm p a).sign := by
  have hconj : mulZModPerm p a = (rowToZMod p).permCongr (mulFinPerm p a) := by
    ext x
    have h := rowToZMod_mulFinPerm p a ((rowToZMod p).symm x)
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, mulZModPerm_apply] at h ⊢
    exact h.symm
  rw [← sign_mulZModPerm_eq_sign_mulUnitsPerm a, hconj, Equiv.Perm.sign_permCongr]

private lemma pow_eq_pow_of_modEq {ζ : ℂ} {p a b : ℕ} (hp : ζ ^ p = 1) (h : a ≡ b [MOD p]) :
    ζ ^ a = ζ ^ b := by
  conv_lhs => rw [← Nat.div_add_mod a p, pow_add, pow_mul, hp, one_pow, one_mul]
  conv_rhs => rw [← Nat.div_add_mod b p, pow_add, pow_mul, hp, one_pow, one_mul]
  rw [h]

/-- Equation: Applying the $q$-th power map $\sigma : \zeta \mapsto \zeta^q$
(with $p \nmid q$) permutes the rows of $V$ according to $\tau_q$, multiplying $\det(V)$ by
$\mathrm{sgn}(\tau_q)$. -/
theorem det_vandermondeRoots_pow {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (q : ℕ) (hq : (q : ZMod p) ≠ 0) :
    (vandermondeRoots p (ζ ^ q)).det =
      ((mulUnitsPerm p (Units.mk0 (q : ZMod p) hq)).sign : ℂ) * (vandermondeRoots p ζ).det := by
  let u : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq
  have hmat : vandermondeRoots p (ζ ^ q) = (vandermondeRoots p ζ).submatrix (mulFinPerm p u) id :=
    by
    ext i j
    simp only [vandermondeRoots_apply, Matrix.submatrix_apply, id_eq]
    congr 1
    have hmod : (((mulFinPerm p u i).1 + 1 : ℕ) : ZMod p) = ((q * (i.1 + 1) : ℕ) : ZMod p) := by
      have h := rowToZMod_mulFinPerm p u i
      rw [rowToZMod_apply, rowToZMod_apply] at h
      simpa [u, Nat.cast_mul] using h
    have hnat : (mulFinPerm p u i).1 + 1 ≡ q * (i.1 + 1) [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp hmod
    rw [← pow_mul]
    exact pow_eq_pow_of_modEq hζ.pow_eq_one hnat.symm
  rw [hmat, Matrix.det_permute, sign_mulFinPerm_eq_sign_mulUnitsPerm]

/-- Inversion-count form of Equation:
$\det(V(\zeta^q, \ldots, \zeta^{pq})) = (-1)^\mu \det(V)$. -/
theorem det_vandermondeRoots_pow_eq_neg_one_pow_inversions {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (q : ℕ) (hq : (q : ZMod p) ≠ 0) :
    (vandermondeRoots p (ζ ^ q)).det =
      (-1 : ℂ) ^ inversionCount (mulFinPerm p (Units.mk0 (q : ZMod p) hq)) *
        (vandermondeRoots p ζ).det := by
  rw [det_vandermondeRoots_pow hζ q hq, ← sign_mulFinPerm_eq_sign_mulUnitsPerm,
    sign_eq_neg_one_pow_inversions]
  simp

private def mulUnitsHom (p : ℕ) : (ZMod p)ˣ →* Equiv.Perm (ZMod p)ˣ where
  toFun := mulUnitsPerm p
  map_one' := by
    ext x
    simp [mulUnitsPerm]
  map_mul' a b := by
    ext x
    simp [mulUnitsPerm]

private lemma sign_mulUnitsPerm_of_generator {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (mulUnitsPerm p g).sign = -1 := by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg_ne_one : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hcycle : (mulUnitsPerm p g).IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · simp [hg_ne_one]
    · intro x _
      obtain ⟨m, rfl⟩ := hg x
      refine ⟨m, ?_⟩
      have hpow : mulUnitsPerm p g ^ m = mulUnitsPerm p (g ^ m) :=
        (map_zpow (mulUnitsHom p) g m).symm
      rw [hpow, mulUnitsPerm_apply, mul_one]
  have hsupp : (mulUnitsPerm p g).support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, mulUnitsPerm_apply, Finset.mem_univ, hg_ne_one]
  rw [hcycle.sign, hsupp, Finset.card_univ, ZMod.card_units]
  have heven : Even (p - 1) := Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) ⟨0, rfl⟩
  rw [heven.neg_one_pow]

private lemma legendreSym_of_generator {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    legendreSym p (g.val.val : ℤ) = -1 := by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  have hg0 : ((g.val.val : ℤ) : ZMod p) ≠ 0 := by
    simp
  rcases legendreSym.eq_one_or_neg_one (p := p) hg0 with h1 | hm1
  · exfalso
    rw [legendreSym.eq_one_iff (p := p) hg0] at h1
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
    obtain ⟨r, hr⟩ := h1
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact g.ne_zero hr
    let u : (ZMod p)ˣ := Units.mk0 r hr0
    have hu2 : u ^ 2 = g := by
      ext
      simp [u, sq, hr]
    have heven : Even (p - 1) := Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := heven
    have hpow : g ^ m = 1 := by
      rw [← hu2, ← pow_mul, two_mul, ← hm, ZMod.units_pow_card_sub_one_eq_one]
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hm_pos : 0 < m := by omega
    have hm_lt : m < p - 1 := by omega
    exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt)
  · exact hm1

/-- Zolotarev's lemma: For an odd prime $p$ and any unit
$a \in (\mathbb{Z}/p\mathbb{Z})^\times$, the Legendre symbol $\left(\frac{a}{p}\right)$ equals
the signature $\mathrm{sgn}(\tau_a)$ of multiplication by $a$ on
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem zolotarev_lemma {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    legendreSym p (a.val.val : ℤ) = ((mulUnitsPerm p a).sign : ℤ) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k, hk⟩ := hg a
  have hord_pos : 0 < orderOf g := orderOf_pos g
  let i : ℕ := (k % (orderOf g : ℤ)).toNat
  have hi_eq : g ^ i = a := by
    have hk_mod : g ^ k = g ^ (k % (orderOf g : ℤ)) := (zpow_mod_orderOf g k).symm
    have hnonneg : 0 ≤ k % (orderOf g : ℤ) :=
      Int.emod_nonneg k (Nat.cast_ne_zero.mpr hord_pos.ne')
    have hk' : g ^ k = a := hk
    rw [← hk', hk_mod, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  have hleg_pow : legendreSym p ((g ^ i).val.val : ℤ) = (legendreSym p (g.val.val : ℤ)) ^ i := by
    induction i with
    | zero =>
      simp [Units.val_one, ZMod.val_one]
    | succ n ih =>
      rw [pow_succ', pow_succ', ← ih]
      have hcast_eq : (((g * g ^ n).val.val : ℤ) : ZMod p) =
          ((((g.val.val : ℤ) * ((g ^ n).val.val : ℤ)) : ℤ) : ZMod p) := by
        simp
      have hmod_eq : (((g * g ^ n).val.val : ℤ) % p) =
          (((g.val.val : ℤ) * ((g ^ n).val.val : ℤ)) % p) :=
        (ZMod.intCast_eq_intCast_iff _ _ p).mp hcast_eq
      rw [legendreSym.mod p ((g * g ^ n).val.val : ℤ), hmod_eq,
        ← legendreSym.mod p ((g.val.val : ℤ) * ((g ^ n).val.val : ℤ)), legendreSym.mul]
  have hsign_pow :
      ((mulUnitsPerm p (g ^ i)).sign : ℤ) = ((mulUnitsPerm p g).sign : ℤ) ^ i := by
    have hhom : mulUnitsPerm p (g ^ i) = mulUnitsPerm p g ^ i :=
      map_pow (mulUnitsHom p) g i
    rw [hhom, map_pow, Units.val_pow_eq_pow_val]
  rw [← hi_eq, hleg_pow, hsign_pow, legendreSym_of_generator hp2 hg,
    sign_mulUnitsPerm_of_generator hp2 hg]
  simp

/-- Integer-argument form of Zolotarev's lemma: for an odd prime $p$ and any integer $a$ with
$p \nmid a$, $\left(\frac{a}{p}\right) = \mathrm{sgn}(\tau_{a \bmod p})$. -/
theorem zolotarev_lemma_int {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = ((mulUnitsPerm p (Units.mk0 (a : ZMod p) ha)).sign : ℤ) := by
  rw [← zolotarev_lemma hp2 (Units.mk0 (a : ZMod p) ha)]
  have hcast_eq : ((a : ℤ) : ZMod p) = (((Units.mk0 (a : ZMod p) ha).val.val : ℤ) : ZMod p) := by
    simp
  have hmod_eq : a % p = ((Units.mk0 (a : ZMod p) ha).val.val : ℤ) % p :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mp hcast_eq
  rw [legendreSym.mod p a, hmod_eq,
    ← legendreSym.mod p (((Units.mk0 (a : ZMod p) ha).val.val : ℤ))]

end Papers.arxiv_2610_35990
