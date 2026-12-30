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
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(k : R), by rw [hk]; push_cast; rfl⟩⟩
  rintro ⟨y, hy⟩
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
  obtain ⟨f, hf⟩ : (y : ℂ) ∈ (aeval (R := ℤ) ζ).range :=
    Algebra.adjoin_singleton_eq_range_aeval ℤ ζ ▸ y.2
  have haeval : aeval ζ (C n - C (q : ℤ) * f) = 0 := by
    have hy_coe : (n : ℂ) = (q : ℤ) * (y : ℂ) := congrArg Subtype.val hy
    change aeval ζ f = (y : ℂ) at hf
    simp [hf, hy_coe]
  obtain ⟨g, hg⟩ : cyclotomic p ℤ ∣ C n - C (q : ℤ) * f := by
    rw [cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) haeval
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hmap := congrArg (Polynomial.map φ) hg
  have hq_phi : φ (q : ℤ) = 0 := by simp [φ]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hq_phi,
    C_0, zero_mul, sub_zero] at hmap
  have hmonic : (cyclotomic p ℤ).Monic := cyclotomic.monic p ℤ
  have hg_zero : g.map φ = 0 := by
    by_contra hg_ne
    have hdeg := (hmonic.map φ).natDegree_mul' hg_ne
    rw [← hmap, natDegree_C, hmonic.natDegree_map, natDegree_cyclotomic, Nat.totient_prime hp]
      at hdeg
    have := hp.two_le
    omega
  rw [hg_zero, mul_zero, C_eq_zero] at hmap
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mp hmap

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
  let d : R := detVInAdjoin p ζ
  let s : R := ((legendreSym p q : ℤ) : R)
  let lhs : R := s - d ^ (q - 1)
  let c : ℤ := (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ p
  have hq_mod : (q : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff q p).not.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hq_mod' : ((q : ℤ) : ZMod p) ≠ 0 := by simpa using hq_mod
  have hdet_eq : detVPowInAdjoin p q ζ = s * d := by
    apply Subtype.val_injective
    push_cast [s, d]
    rw [coe_detVPowInAdjoin, coe_detVInAdjoin, det_vandermondeRoots_pow hζ q hq_mod,
      zolotarev_lemma_int hp2 hq_mod']
    simp
  have hdet_sq : d ^ 2 = (c : R) := by
    apply Subtype.val_injective
    simp [d, c, coe_detVInAdjoin, det_vandermondeRoots_sq (hp.out.odd_of_ne_two hp2) hζ]
  have hmul_c : lhs * (c : R) ∈ I := by
    have hfrob : s * d - d ^ q ∈ I := hdet_eq ▸ detVPowInAdjoin_sub_detV_pow_mem_span hp.out hζ
    have hpow : d ^ (q - 1) * d = d ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel hq.out.pos]
    have heq : lhs * (c : R) = (s * d - d ^ q) * d := by
      rw [← hdet_sq, sq, ← mul_assoc, sub_mul, hpow]
    exact heq ▸ I.mul_mem_right d hfrob
  have hcop : IsCoprime c (q : ℤ) := by
    have hpq_cop : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out hq.out).mpr hpq)
    have hneg1 : IsCoprime (-1 : ℤ) (q : ℤ) := ⟨-1, 0, by ring⟩
    exact IsCoprime.mul_left hneg1.pow_left hpq_cop.pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have huvR : (u : R) * (c : R) + (v : R) * ((q : ℤ) : R) = 1 := by exact_mod_cast huv
  have heq : lhs = (u : R) * (lhs * (c : R)) + (lhs * (v : R)) * ((q : ℤ) : R) := by
    linear_combination -lhs * huvR
  change lhs ∈ I
  rw [heq]
  exact I.add_mem (I.mul_mem_left _ hmul_c) (I.mul_mem_left _ (Ideal.subset_span rfl))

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
  let a : ℤ := legendreSym p q
  let s : ℤ := (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4)
  let b : ℤ := s * legendreSym q p
  have hsum : ((a - b : ℤ) : R) ∈ I := by
    have hadd := I.add_mem (legendreSym_congr_detV_pow hp2 hpq hζ)
      (detV_pow_congr_legendreSym hp2 hq2 hζ)
    simpa [a, b, s, sub_add_sub_cancel] using hadd
  have hdvd : (q : ℤ) ∣ a - b := (int_cast_mem_ideal_span_iff_dvd hp.out hζ _).mp hsum
  have hq_mod : ((q : ℤ) : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using
      fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hp_mod : ((p : ℤ) : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using
      fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  have ha1 : |a| = 1 := by
    rcases legendreSym.eq_one_or_neg_one (p := p) hq_mod with h | h <;> simp [a, h]
  have hb1 : |b| = 1 := by
    rcases legendreSym.eq_one_or_neg_one (p := q) hp_mod with h | h <;>
      simp [b, s, h]
  have hq3 : (3 : ℤ) ≤ q := by have := hq.out.two_le; omega
  have habs : |a - b| < (q : ℤ) := by
    have htri := abs_sub a b
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd habs)

end Papers.arxiv_2610_35990
