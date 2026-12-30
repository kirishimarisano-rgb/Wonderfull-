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

public import Mathlib.RingTheory.Adjoin.Basic
public import Papers.arxiv_2610_35990.Zolotarev

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Law of Quadratic Reciprocity via Vandermonde Matrix

Formalizes Section 4 and Theorem 1 of Hongshen Chua,
*Quadratic Reciprocity via Vandermonde Matrix* (`arXiv:2610.35990v1`): lifting $\det(V)$ and
$\det(\sigma(V))$ to the cyclotomic ring $\mathbb{Z}[\zeta]$, establishing the Frobenius congruence
$\det(\sigma(V)) \equiv \det(V)^q \pmod{q\mathbb{Z}[\zeta]}$, deriving Equations
and, proving $\mathbb{Z} \cap q\mathbb{Z}[\zeta] = q\mathbb{Z}$ via the
$\mathbb{Z}$-basis $\{1, \zeta, \ldots, \zeta^{p-2}\}$ of $\mathbb{Z}[\zeta]$, and deducing
Gauss' law of quadratic reciprocity
$$\left(\frac{q}{p}\right) = (-1)^{(p - 1)(q - 1)/4}\left(\frac{p}{q}\right).$$

## Main declarations

- `Papers.arxiv_2610_35990.detVInAdjoin`: $\det(V)$ as an element of
  $\mathbb{Z}[\zeta] = \mathrm{Algebra.adjoin}\ \mathbb{Z}\ \{\zeta\}$.
- `Papers.arxiv_2610_35990.detVPowInAdjoin`: $\det(V(\zeta^q, \ldots, \zeta^{pq}))$ in
  $\mathbb{Z}[\zeta]$.
- `Papers.arxiv_2610_35990.int_cast_mem_ideal_span_iff_dvd`:
  $\mathbb{Z} \cap q\mathbb{Z}[\zeta] = q\mathbb{Z}$ via the cyclotomic minimal polynomial.
- `Papers.arxiv_2610_35990.detVPowInAdjoin_sub_detV_pow_mem_span`: Frobenius congruence
  $\det(\sigma(V)) \equiv \det(V)^q \pmod{q\mathbb{Z}[\zeta]}$.
- `Papers.arxiv_2610_35990.legendreSym_congr_detV_pow`: Equation,
  $\left(\frac{q}{p}\right) \equiv \det(V)^{q - 1} \pmod{q\mathbb{Z}[\zeta]}$.
- `Papers.arxiv_2610_35990.detV_pow_congr_legendreSym`: Equation,
  $\det(V)^{q - 1} \equiv (-1)^{(p - 1)(q - 1)/4}\left(\frac{p}{q}\right)
  \pmod{q\mathbb{Z}[\zeta]}$.
- `Papers.arxiv_2610_35990.law_of_quadratic_reciprocity`: Theorem 1.

## Source correspondence

- Cyclotomic ring lift and Frobenius congruence (lines 133–134): `detVInAdjoin`,
  `detVPowInAdjoin`, `detVPowInAdjoin_sub_detV_pow_mem_span`.
- Equation (lines 134–144): `legendreSym_congr_detV_pow`.
- Equation (lines 145–152): `detV_pow_congr_legendreSym`.
- $\mathbb{Z} \cap q\mathbb{Z}[\zeta] = q\mathbb{Z}$ (line 167):
  `int_cast_mem_ideal_span_iff_dvd`.
- Theorem 1 (`\label{Th: Law of quadratic reciprocity}`, lines 44–49, 132–166):
  `law_of_quadratic_reciprocity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_35990

open Finset Matrix Polynomial

/-- The Vandermonde determinant $\det(V(\zeta^1, \ldots, \zeta^p))$ viewed as an element of the
cyclotomic subring $\mathbb{Z}[\zeta] = \mathrm{Algebra.adjoin}\ \mathbb{Z}\ \{\zeta\}$. -/
noncomputable def detVInAdjoin (p : ℕ) (ζ : ℂ) : Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  (Matrix.of fun i j : Fin p ↦
    (⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : Algebra.adjoin ℤ ({ζ} : Set ℂ)) ^
      ((i.1 + 1) * j.1)).det

/-- Coercion of `detVInAdjoin p ζ` to $\mathbb{C}$ equals `(vandermondeRoots p ζ).det`. -/
theorem coe_detVInAdjoin (p : ℕ) (ζ : ℂ) :
    ((detVInAdjoin p ζ : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) = (vandermondeRoots p ζ).det := by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  change (R.val : R →+* ℂ) (detVInAdjoin p ζ) = (vandermondeRoots p ζ).det
  unfold detVInAdjoin
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [vandermondeRoots_apply, pow_mul]

/-- The determinant $\det(V(\zeta^q, \ldots, \zeta^{pq}))$ viewed inside $\mathbb{Z}[\zeta]$. -/
noncomputable def detVPowInAdjoin (p q : ℕ) (ζ : ℂ) : Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  (Matrix.of fun i j : Fin p ↦
    (⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : Algebra.adjoin ℤ ({ζ} : Set ℂ)) ^
      (q * (i.1 + 1) * j.1)).det

/-- Coercion of `detVPowInAdjoin p q ζ` to $\mathbb{C}$ equals
`(vandermondeRoots p (ζ ^ q)).det`. -/
theorem coe_detVPowInAdjoin (p q : ℕ) (ζ : ℂ) :
    ((detVPowInAdjoin p q ζ : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) =
      (vandermondeRoots p (ζ ^ q)).det := by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  change (R.val : R →+* ℂ) (detVPowInAdjoin p q ζ) = (vandermondeRoots p (ζ ^ q)).det
  unfold detVPowInAdjoin
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
    vandermondeRoots_apply, pow_mul, mul_assoc]
  rfl

/-- Intersection $\mathbb{Z} \cap q\mathbb{Z}[\zeta] = q\mathbb{Z}$: since the cyclotomic
polynomial $\Phi_p(x)$ is irreducible over $\mathbb{Z}$ of degree $p - 1 \ge 1$, every element
of $\mathbb{Z}[\zeta]$ has a unique $\mathbb{Z}$-linear representation in
$\{1, \zeta, \ldots, \zeta^{p - 2}\}$, so an integer $n$ lies in $q\mathbb{Z}[\zeta]$ if and
only if $q \mid n$. -/
theorem int_cast_mem_ideal_span_iff_dvd {p q : ℕ} (hp : Nat.Prime p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (n : ℤ) :
    ((n : Algebra.adjoin ℤ ({ζ} : Set ℂ)) ∈
      Ideal.span {((q : ℤ) : Algebra.adjoin ℤ ({ζ} : Set ℂ))}) ↔ (q : ℤ) ∣ n := by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · have hy0 : (n : ℂ) = 0 := by simpa using congrArg Subtype.val hy
      exact zero_dvd_iff.mpr (Int.cast_eq_zero.mp hy0)
    · rcases eq_or_ne q 1 with rfl | hq1
      · simp
      · have : NeZero q := ⟨hq0⟩
        have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
        have hy_mem : (y : ℂ) ∈ (Polynomial.aeval (R := ℤ) ζ).range := by
          rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ ζ]
          exact y.2
        obtain ⟨f, hf⟩ := hy_mem
        have hf' : Polynomial.aeval ζ f = (y : ℂ) := hf
        have hy_coe : (n : ℂ) = (q : ℤ) * (y : ℂ) := congrArg Subtype.val hy
        have haeval : Polynomial.aeval ζ (Polynomial.C n - Polynomial.C (q : ℤ) * f) = 0 := by
          simp [*]
        have hmonic : (Polynomial.cyclotomic p ℤ).Monic := Polynomial.cyclotomic.monic p ℤ
        have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
          Polynomial.cyclotomic.irreducible_rat hp.pos
        have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 := by
                  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
                  exact hζ.isRoot_cyclotomic hp.pos
        have hmin_rat : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
          (minpoly.eq_of_irreducible_of_monic hirr hroot (Polynomial.cyclotomic.monic p ℚ)).symm
        have hdvd_rat : (cyclotomic p ℤ).map (algebraMap ℤ ℚ) ∣
          (C n - C (q : ℤ) * f).map (algebraMap ℤ ℚ) := by
          rw [map_cyclotomic, ← hmin_rat]
          refine minpoly.dvd ℚ ζ ?_
          rw [aeval_map_algebraMap]
          exact haeval
        have hdvd_int : Polynomial.cyclotomic p ℤ ∣ Polynomial.C n - Polynomial.C (q : ℤ) * f :=
          ((hmonic.isPrimitive).dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)).mpr hdvd_rat
        obtain ⟨g, hg⟩ := hdvd_int
        let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
        have hmap := congrArg (Polynomial.map φ) hg
        have hq_phi : φ (q : ℤ) = 0 := by simp [φ]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hq_phi,
          Polynomial.C_0, zero_mul, sub_zero] at hmap
        let Φ : (ZMod q)[X] := (Polynomial.cyclotomic p ℤ).map φ
        have hΦ_monic : Φ.Monic := hmonic.map φ
        have hΦ_deg : Φ.natDegree = p - 1 := by
          rw [hmonic.natDegree_map, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
        have hg_zero : g.map φ = 0 := by
          by_contra hg_ne
          have hdeg : (Φ * g.map φ).natDegree = Φ.natDegree + (g.map φ).natDegree :=
            hΦ_monic.natDegree_mul' hg_ne
          rw [← hmap, Polynomial.natDegree_C, hΦ_deg] at hdeg
          have hp2 := hp.two_le
          omega
        rw [hg_zero, mul_zero, Polynomial.C_eq_zero] at hmap
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mp hmap
  · rintro ⟨k, rfl⟩
    exact ⟨(k : R), by push_cast; rfl⟩

/-- Frobenius congruence in $\mathbb{Z}[\zeta]$: for prime $q$,
$\det(\sigma(V)) \equiv \det(V)^q \pmod{q\mathbb{Z}[\zeta]}$. -/
theorem detVPowInAdjoin_sub_detV_pow_mem_span {p q : ℕ} (hp : Nat.Prime p) [hq : Fact q.Prime]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    detVPowInAdjoin p q ζ - detVInAdjoin p ζ ^ q ∈
      Ideal.span {((q : ℤ) : Algebra.adjoin ℤ ({ζ} : Set ℂ))} := by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let I : Ideal R := Ideal.span {((q : ℤ) : R)}
  have hchar : CharP (R ⧸ I) q := by
      constructor
      intro m
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, ← Int.cast_natCast m,
        int_cast_mem_ideal_span_iff_dvd hp hζ (m : ℤ), Int.ofNat_dvd]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  let mk : R →+* R ⧸ I := Ideal.Quotient.mk I
  let fr : R →+* R ⧸ I := (frobenius (R ⧸ I) q).comp mk
  have hfr_apply : ∀ x : R, fr x = mk x ^ q := fun x ↦ frobenius_def q (mk x)
  have hmat : mk.mapMatrix (Matrix.of fun i j : Fin p ↦ (⟨ζ,
    Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : R) ^ (q * (i.1 + 1) * j.1)) =
      fr.mapMatrix (Matrix.of fun i j : Fin p ↦ (⟨ζ,
        Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : R) ^ ((i.1 + 1) * j.1)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow, hfr_apply,
      pow_mul]
    ring
  calc
    mk (detVPowInAdjoin p q ζ)
      = Matrix.det (mk.mapMatrix (Matrix.of fun i j : Fin p ↦ (⟨ζ,
          Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : R) ^ (q * (i.1 + 1) * j.1))) :=
            RingHom.map_det mk _
    _ = Matrix.det (fr.mapMatrix (Matrix.of fun i j : Fin p ↦ (⟨ζ,
        Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : R) ^ ((i.1 + 1) * j.1))) := by
      rw [hmat]
    _ = fr (detVInAdjoin p ζ) := (RingHom.map_det fr _).symm
    _ = mk (detVInAdjoin p ζ ^ q) := by rw [hfr_apply, map_pow]

/-- Equation: for distinct odd primes $p$ and $q$,
$\left(\frac{q}{p}\right) \equiv \det(V)^{q - 1} \pmod{q\mathbb{Z}[\zeta]}$. -/
theorem legendreSym_congr_detV_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p ≠ q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ((legendreSym p q : ℤ) : Algebra.adjoin ℤ ({ζ} : Set ℂ)) - detVInAdjoin p ζ ^ (q - 1) ∈
      Ideal.span {((q : ℤ) : Algebra.adjoin ℤ ({ζ} : Set ℂ))} := by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let I : Ideal R := Ideal.span {((q : ℤ) : R)}
  have hq_mod : (q : ZMod p) ≠ 0 := by
    intro h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp ((ZMod.natCast_eq_zero_iff q p).mp h0))
  have hq_mod' : ((q : ℤ) : ZMod p) ≠ 0 := by simpa
  have hdet_eq :
      detVPowInAdjoin p q ζ = ((legendreSym p q : ℤ) : R) * detVInAdjoin p ζ := by
    apply Subtype.val_injective
    push_cast
    rw [coe_detVPowInAdjoin, coe_detVInAdjoin, det_vandermondeRoots_pow hζ q hq_mod,
      zolotarev_lemma_int hp2 hq_mod']
    simp
  let c : ℤ := (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ p
  have hdet_sq : detVInAdjoin p ζ ^ 2 = ((c : ℤ) : R) := by
    apply Subtype.val_injective
    push_cast
    rw [coe_detVInAdjoin, det_vandermondeRoots_sq (hp.out.odd_of_ne_two hp2) hζ]
    simp [c]
  have hfrob :
      ((legendreSym p q : ℤ) : R) * detVInAdjoin p ζ - detVInAdjoin p ζ ^ q ∈ I := by
    rw [← hdet_eq]
    exact detVPowInAdjoin_sub_detV_pow_mem_span hp.out hζ
  have hq1 : 1 ≤ q := hq.out.one_lt.le
  have hmul_det :
      (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)) * ((c : ℤ) : R) ∈ I := by
    have hpow_eq :
        detVInAdjoin p ζ ^ (q - 1) * detVInAdjoin p ζ ^ 2 =
          detVInAdjoin p ζ ^ q * detVInAdjoin p ζ := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have heq :
        (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)) * ((c : ℤ) : R) =
          (((legendreSym p q : ℤ) : R) * detVInAdjoin p ζ - detVInAdjoin p ζ ^ q) *
            detVInAdjoin p ζ := by
      calc
              (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)) * ((c : ℤ) : R)
                = (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)) *
                    detVInAdjoin p ζ ^ 2 := by rw [hdet_sq]
              _ = ((legendreSym p q : ℤ) : R) * detVInAdjoin p ζ ^ 2 -
                    detVInAdjoin p ζ ^ (q - 1) * detVInAdjoin p ζ ^ 2 := sub_mul _ _ _
              _ = ((legendreSym p q : ℤ) : R) * detVInAdjoin p ζ ^ 2 -
                    detVInAdjoin p ζ ^ q * detVInAdjoin p ζ := by rw [hpow_eq]
              _ = (((legendreSym p q : ℤ) : R) * detVInAdjoin p ζ - detVInAdjoin p ζ ^ q) *
                    detVInAdjoin p ζ := by ring
    rw [heq]
    exact Ideal.mul_mem_right _ I hfrob
  have hcop : IsCoprime c (q : ℤ) := by
    have hpq_cop : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out hq.out).mpr hpq)
    have hneg1 : IsCoprime (-1 : ℤ) (q : ℤ) := ⟨-1, 0, by ring⟩
    exact IsCoprime.mul_left (hneg1.pow_left) (hpq_cop.pow_left)
  obtain ⟨u, v, huv⟩ := hcop
  have hbezout : ((u : ℤ) : R) * ((c : ℤ) : R) = 1 - ((v : ℤ) : R) * ((q : ℤ) : R) := by
    have huvR : ((u * c + v * (q : ℤ) : ℤ) : R) = (1 : R) := by simp_all
    push_cast at huvR
    linear_combination huvR
  have hq_mem : ((q : ℤ) : R) ∈ I := Ideal.subset_span rfl
  have h1 :
      (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)) *
        (((u : ℤ) : R) * ((c : ℤ) : R)) ∈ I := by
    rw [← mul_assoc, mul_comm (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)),
      mul_assoc]
    exact Ideal.mul_mem_left I _ hmul_det
  rw [hbezout, mul_sub, mul_one] at h1
  have h2 :
      (((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1)) *
        (((v : ℤ) : R) * ((q : ℤ) : R)) ∈ I := by
    rw [← mul_assoc]
    exact Ideal.mul_mem_left I _ hq_mem
  have hsub : ((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1) ∈ I := by
    simpa using I.add_mem h1 h2
  exact hsub

/-- Equation: for distinct odd primes $p$ and $q$,
$\det(V)^{q - 1} \equiv (-1)^{(p - 1)(q - 1)/4}\left(\frac{p}{q}\right)
\pmod{q\mathbb{Z}[\zeta]}$. -/
theorem detV_pow_congr_legendreSym {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    detVInAdjoin p ζ ^ (q - 1) -
        (((-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p : ℤ) :
          Algebra.adjoin ℤ ({ζ} : Set ℂ)) ∈
      Ideal.span {((q : ℤ) : Algebra.adjoin ℤ ({ζ} : Set ℂ))} := by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let I : Ideal R := Ideal.span {((q : ℤ) : R)}
  let c : ℤ := (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ p
  have hdet_sq : detVInAdjoin p ζ ^ 2 = ((c : ℤ) : R) := by
    apply Subtype.val_injective
    push_cast
    rw [coe_detVInAdjoin, det_vandermondeRoots_sq (hp.out.odd_of_ne_two hp2) hζ]
    simp [c]
  have hq_even : q - 1 = 2 * ((q - 1) / 2) := by
    obtain ⟨b, hb⟩ := hq.out.odd_of_ne_two hq2
    omega
  have hdet_pow : detVInAdjoin p ζ ^ (q - 1) = ((c ^ ((q - 1) / 2) : ℤ) : R) := by
    conv_lhs => rw [hq_even]
    rw [pow_mul, hdet_sq, Int.cast_pow]
  rw [hdet_pow, ← Int.cast_sub]
  suffices hdvd :
      (q : ℤ) ∣ c ^ ((q - 1) / 2) - (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.cast_mul]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp [c]
  push_cast
  have hexp_eq : ((p - 1) / 2) * ((q - 1) / 2) = (p - 1) * (q - 1) / 4 := by
    obtain ⟨a, ha⟩ := hp.out.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hq.out.odd_of_ne_two hq2
    have ha' : (p - 1) / 2 = a := by omega
    have hb' : (q - 1) / 2 = b := by omega
    have hab : (p - 1) * (q - 1) = (a * b) * 4 := by
      rw [show p - 1 = 2 * a by omega, show q - 1 = 2 * b by omega] ; ring
    rw [ha', hb', hab, Nat.mul_div_cancel _ (by omega)]
  have hq_half : (q - 1) / 2 = q / 2 := by omega
  have hp_zmod : ((p : ℤ) : ZMod q) = (p : ZMod q) := Int.cast_natCast p
  rw [mul_pow, ← pow_mul, ← pow_mul, hexp_eq, mul_comm p ((q - 1) / 2), pow_mul, hq_half,
    ← hp_zmod, ← legendreSym.eq_pow (p := q) (p : ℤ)]
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hleg_pow : legendreSym q p ^ p = legendreSym q p := by
    by_cases hpq : p = q
    · subst hpq
      rw [legendreSym.mod p p, Int.emod_self, legendreSym.at_zero, zero_pow hp.out.ne_zero]
    · have hp_mod : ((p : ℤ) : ZMod q) ≠ 0 := by
        intro h0; have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp (by simpa using h0)
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd).symm
      rcases legendreSym.eq_one_or_neg_one q hp_mod with h1 | hm1
      · rw [h1, one_pow]
      · rw [hm1, hp_odd.neg_one_pow]
  have hleg_pow_zmod : ((legendreSym q p : ZMod q)) ^ p = (legendreSym q p : ZMod q) := by
    rw [← Int.cast_pow, hleg_pow]
  rw [hleg_pow_zmod, sub_self]

/-- Theorem 1 (`\label{Th: Law of quadratic reciprocity}`, Gauss' Law of Quadratic Reciprocity):
For distinct odd primes $p$ and $q$,
$$\left(\frac{q}{p}\right) = (-1)^{(p - 1)(q - 1)/4} \left(\frac{p}{q}\right).$$ -/
theorem law_of_quadratic_reciprocity {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    legendreSym p q = (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p := by
  let ζ : ℂ := zeta p
  have hζ : IsPrimitiveRoot ζ p := isPrimitiveRoot_zeta hp.out.ne_zero
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let I : Ideal R := Ideal.span {((q : ℤ) : R)}
  have h2 : ((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1) ∈ I :=
    legendreSym_congr_detV_pow hp2 hpq hζ
  have h3 :
      detVInAdjoin p ζ ^ (q - 1) -
        (((-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p : ℤ) : R) ∈ I :=
    detV_pow_congr_legendreSym hp2 hq2 hζ
  have hsum :
      (((legendreSym p q - (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p : ℤ)) : R) ∈ I := by
    have heq : ((legendreSym p q - (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p : ℤ) : R) =
          ((legendreSym p q : ℤ) : R) - detVInAdjoin p ζ ^ (q - 1) +
            (detVInAdjoin p ζ ^ (q - 1) - ((-1 : ℤ) ^ ((p - 1) * (q -
              1) / 4) * legendreSym q p : ℤ) : R) := by
          push_cast
          ring
    rw [heq]
    exact I.add_mem h2 h3
  have hdvd : (q : ℤ) ∣ legendreSym p q - (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym q p :=
    (int_cast_mem_ideal_span_iff_dvd hp.out hζ _).mp hsum
  have hq_mod : ((q : ℤ) : ZMod p) ≠ 0 :=
    by
      intro h0
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp ((ZMod.natCast_eq_zero_iff q p).mp
        (by simpa using h0)))
  have hp_mod : ((p : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp ((ZMod.natCast_eq_zero_iff p q).mp
      (by simpa using h0))).symm
  have hleg_qp : legendreSym p q = 1 ∨ legendreSym p q = -1 :=
    legendreSym.eq_one_or_neg_one (p := p) hq_mod
  have hleg_pq : legendreSym q p = 1 ∨ legendreSym q p = -1 :=
    legendreSym.eq_one_or_neg_one (p := q) hp_mod
  have hsign : (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) = 1 ∨ (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) = -1 :=
    neg_one_pow_eq_or ℤ ((p - 1) * (q - 1) / 4)
  have hq3 : (3 : ℤ) ≤ q := by
    have := hq.out.two_le
    omega
  obtain ⟨k, hk⟩ := hdvd
  rcases hleg_qp with hqp | hqp <;>
    rcases hleg_pq with hpq' | hpq' <;>
    rcases hsign with hs | hs <;>
    rw [hqp, hpq', hs] at hk ⊢ <;>
    (rcases lt_trichotomy k 0 with hkneg | rfl | hkpos <;> nlinarith)

end Papers.arxiv_2610_35990
