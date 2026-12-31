module

public import CyclicUnfolding.Facets
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope

/-!
# Curves whose ordered quadruples have a constant orientation

For `x ↦ (x, f x, g x)` with `f'' ≠ 0` and `f'' g''' - f''' g'' ≠ 0` on an interval, four different
points are never coplanar (three applications of Rolle's theorem), so by connectedness all ordered
quadruples have the same orientation. This is the case of Pólya's theorem on Wronskians that is
needed for Theorem 2.
-/

@[expose] public section

open Set

namespace CyclicUnfolding

/-- Rolle's theorem on an interval of any kind. -/
theorem rolle {I : Set ℝ} (hI : I.OrdConnected) {φ φ' : ℝ → ℝ}
    (h : ∀ x ∈ I, HasDerivWithinAt φ (φ' x) I x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (e : φ x = φ y) : ∃ z ∈ interior I, x < z ∧ z < y ∧ φ' z = 0 := by
  have sub : Icc x y ⊆ I := hI.out hx hy
  obtain ⟨z, hz, h0⟩ := exists_hasDerivAt_eq_zero (f' := φ') hxy
    (fun z hz => ((h z (sub hz)).continuousWithinAt).mono sub) e
    (fun z hz => (h z (sub (Ioo_subset_Icc_self hz))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2) sub))
  exact ⟨z, interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo hz, hz.1, hz.2, h0⟩

/-- The hypotheses of Theorem 2, with the derivatives as explicit functions. No continuity of the
third derivatives is needed. -/
structure MonotoneECT (I : Set ℝ) (f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ) : Prop where
  conn : I.OrdConnected
  df : ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x
  df₁ : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x
  df₂ : ∀ x ∈ I, HasDerivWithinAt f₂ (f₃ x) I x
  dg : ∀ x ∈ I, HasDerivWithinAt g (g₁ x) I x
  dg₁ : ∀ x ∈ I, HasDerivWithinAt g₁ (g₂ x) I x
  dg₂ : ∀ x ∈ I, HasDerivWithinAt g₂ (g₃ x) I x
  mono_f : (∀ x ∈ I, 0 ≤ f₁ x) ∨ (∀ x ∈ I, f₁ x ≤ 0)
  mono_g : (∀ x ∈ I, 0 ≤ g₁ x) ∨ (∀ x ∈ I, g₁ x ≤ 0)
  f₂_ne : ∀ x ∈ I, f₂ x ≠ 0
  g₂_ne : ∀ x ∈ I, g₂ x ≠ 0
  wronskian_ne : ∀ x ∈ I, f₂ x * g₃ x - f₃ x * g₂ x ≠ 0

/-- The part of the hypotheses that gives all ordered quadruples the same orientation. The two
nonvanishing conditions are needed only in the interior of the interval. -/
structure ChebyshevCurve (I : Set ℝ) (f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ) : Prop where
  conn : I.OrdConnected
  df : ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x
  df₁ : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x
  df₂ : ∀ x ∈ I, HasDerivWithinAt f₂ (f₃ x) I x
  dg : ∀ x ∈ I, HasDerivWithinAt g (g₁ x) I x
  dg₁ : ∀ x ∈ I, HasDerivWithinAt g₁ (g₂ x) I x
  dg₂ : ∀ x ∈ I, HasDerivWithinAt g₂ (g₃ x) I x
  f₂_ne : ∀ x ∈ interior I, f₂ x ≠ 0
  wronskian_ne : ∀ x ∈ interior I, f₂ x * g₃ x - f₃ x * g₂ x ≠ 0

/-- The point `(α x, β f x, γ g x)` of the scaled curve. -/
noncomputable def crv (α β γ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : E3 := !₂[α * x, β * f x, γ * g x]

theorem vol_crv (α β γ : ℝ) (f g : ℝ → ℝ) (x y z u : ℝ) :
    vol (crv α β γ f g x) (crv α β γ f g y) (crv α β γ f g z) (crv α β γ f g u) =
      α * β * γ * ((u - x) * ((f y - f x) * (g z - g x) - (g y - g x) * (f z - f x)) +
        (f u - f x) * ((g y - g x) * (z - x) - (y - x) * (g z - g x)) +
        (g u - g x) * ((y - x) * (f z - f x) - (f y - f x) * (z - x))) := by
  simp [vol, det3, crv]; ring

variable {I : Set ℝ} {f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ}

theorem MonotoneECT.chebyshevCurve (H : MonotoneECT I f f₁ f₂ f₃ g g₁ g₂ g₃) :
    ChebyshevCurve I f f₁ f₂ f₃ g g₁ g₂ g₃ :=
  ⟨H.conn, H.df, H.df₁, H.df₂, H.dg, H.dg₁, H.dg₂, fun x hx => H.f₂_ne x (interior_subset hx),
    fun x hx => H.wronskian_ne x (interior_subset hx)⟩

/-- Three points of the graph of a function with nonvanishing second derivative are not
collinear. -/
theorem planar_ne_zero (hI : I.OrdConnected) (df : ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x)
    (df₁ : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x) (h2 : ∀ x ∈ interior I, f₂ x ≠ 0)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z) :
    (y - x) * (f z - f x) - (f y - f x) * (z - x) ≠ 0 := by
  intro h
  have d (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt
      (fun s => (y - x) * (f s - f x) - (f y - f x) * (s - x))
      ((y - x) * f₁ s - (f y - f x)) I s := by
    have := (((df s hs).sub_const (f x)).const_mul (y - x)).sub
      (((hasDerivWithinAt_id s I).sub_const x).const_mul (f y - f x))
    exact this.congr_deriv (by ring)
  have d1 (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt
      (fun s => (y - x) * f₁ s - (f y - f x)) ((y - x) * f₂ s) I s :=
    ((df₁ s hs).const_mul (y - x)).sub_const _
  obtain ⟨p, hp, _, p2, p0⟩ := rolle hI d hx hy hxy (by ring)
  obtain ⟨q, hq, q1, _, q0⟩ := rolle hI d hy hz hyz (by rw [h]; ring)
  obtain ⟨r, hr, _, _, r0⟩ := rolle hI d1 (interior_subset hp) (interior_subset hq)
    (p2.trans q1) (by rw [p0, q0])
  exact h2 r hr ((mul_eq_zero.1 r0).resolve_left (by linarith : (0 : ℝ) < y - x).ne')

/-- Four points of the curve are never coplanar. -/
theorem ChebyshevCurve.vol_ne_zero (H : ChebyshevCurve I f f₁ f₂ f₃ g g₁ g₂ g₃) {α β γ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) {x y z u : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hu : u ∈ I) (hxy : x < y) (hyz : y < z) (hzu : z < u) :
    vol (crv α β γ f g x) (crv α β γ f g y) (crv α β γ f g z) (crv α β γ f g u) ≠ 0 := by
  rw [vol_crv]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hγ) fun h => ?_
  set k1 := (f y - f x) * (g z - g x) - (g y - g x) * (f z - f x) with hk1
  set k2 := (g y - g x) * (z - x) - (y - x) * (g z - g x) with hk2
  set k3 := (y - x) * (f z - f x) - (f y - f x) * (z - x) with hk3
  have k3_ne : k3 ≠ 0 := planar_ne_zero H.conn H.df H.df₁ H.f₂_ne hx hy hz hxy hyz
  -- a combination of `1, x, f, g` with four zeros
  have d (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt
      (fun s => (s - x) * k1 + (f s - f x) * k2 + (g s - g x) * k3)
      (k1 + f₁ s * k2 + g₁ s * k3) I s := by
    have := ((((hasDerivWithinAt_id s I).sub_const x).mul_const k1).add
      (((H.df s hs).sub_const (f x)).mul_const k2)).add (((H.dg s hs).sub_const (g x)).mul_const k3)
    exact this.congr_deriv (by ring)
  have d1 (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun s => k1 + f₁ s * k2 + g₁ s * k3)
      (f₂ s * k2 + g₂ s * k3) I s :=
    (((H.df₁ s hs).mul_const k2).const_add k1).add ((H.dg₁ s hs).mul_const k3)
  obtain ⟨p, hp, _, p2, p0⟩ := rolle H.conn d hx hy hxy (by simp only [hk1, hk2, hk3]; ring)
  obtain ⟨q, hq, q1, q2, q0⟩ := rolle H.conn d hy hz hyz (by simp only [hk1, hk2, hk3]; ring)
  obtain ⟨r, hr, r1, _, r0⟩ := rolle H.conn d hz hu hzu
    (by rw [h]; simp only [hk1, hk2, hk3]; ring)
  obtain ⟨a, ha, _, a2, a0⟩ := rolle H.conn d1 (interior_subset hp) (interior_subset hq)
    (p2.trans q1) (by rw [p0, q0])
  obtain ⟨b, hb, b1, _, b0⟩ := rolle H.conn d1 (interior_subset hq) (interior_subset hr)
    (q2.trans r1) (by rw [q0, r0])
  -- the quotient `g'' / f''` takes the same value at `a` and `b`
  have d2 (s : ℝ) (hs : s ∈ interior I) : HasDerivWithinAt (fun s => g₂ s / f₂ s)
      ((g₃ s * f₂ s - g₂ s * f₃ s) / f₂ s ^ 2) (interior I) s :=
    ((H.dg₂ s (interior_subset hs)).mono interior_subset).div
      ((H.df₂ s (interior_subset hs)).mono interior_subset) (H.f₂_ne s hs)
  have quot {s : ℝ} (hs : s ∈ interior I) (h0 : f₂ s * k2 + g₂ s * k3 = 0) :
      g₂ s / f₂ s = -k2 / k3 := by
    rw [div_eq_div_iff (H.f₂_ne s hs) k3_ne]; linarith
  have hc : (interior I).OrdConnected := (Convex.interior H.conn.convex).ordConnected
  obtain ⟨c, hc, _, _, c0⟩ := rolle hc d2 ha hb (a2.trans b1) (by rw [quot ha a0, quot hb b0])
  rw [interior_interior] at hc
  refine H.wronskian_ne c hc ?_
  have := (div_eq_zero_iff.1 c0).resolve_right (pow_ne_zero 2 (H.f₂_ne c hc))
  linarith

/-- A continuous function without zeros on a preconnected set has a constant sign. -/
theorem exists_sign {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {D : X → ℝ} (hD : ContinuousOn D S) (h0 : ∀ p ∈ S, D p ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ p ∈ S, 0 < ε * D p := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨1, one_ne_zero, fun p hp => hp.elim⟩
  refine ⟨D q, h0 q hq, fun p hp => ?_⟩
  by_contra hn
  have hO := (hS.image D hD).ordConnected
  have : (0 : ℝ) ∈ D '' S := by
    rcases lt_or_gt_of_ne (h0 q hq) with h | h
    · exact hO.out (mem_image_of_mem D hq) (mem_image_of_mem D hp) ⟨h.le, by nlinarith⟩
    · exact hO.out (mem_image_of_mem D hp) (mem_image_of_mem D hq) ⟨by nlinarith, h.le⟩
  obtain ⟨r, hr, hr0⟩ := this
  exact h0 r hr hr0

/-- All ordered quadruples of points of the curve have the same orientation. -/
theorem ChebyshevCurve.exists_orientation (H : ChebyshevCurve I f f₁ f₂ f₃ g g₁ g₂ g₃) {α β γ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, ∀ u ∈ I,
      x < y → y < z → z < u → 0 < ε * vol (crv α β γ f g x) (crv α β γ f g y) (crv α β γ f g z)
        (crv α β γ f g u) := by
  let S : Set (ℝ × ℝ × ℝ × ℝ) := {p | (p.1 ∈ I ∧ p.2.1 ∈ I ∧ p.2.2.1 ∈ I ∧ p.2.2.2 ∈ I) ∧
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}
  have hI : Convex ℝ I := H.conn.convex
  have hS : Convex ℝ S := by
    rintro ⟨x, y, z, u⟩ ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ ⟨x', y', z', u'⟩
      ⟨⟨h1', h2', h3', h4'⟩, h5', h6', h7'⟩ a b ha hb hab
    simp only at h1 h2 h3 h4 h5 h6 h7 h1' h2' h3' h4' h5' h6' h7'
    have lt {p q p' q' : ℝ} (h : p < q) (h' : p' < q') : a * p + b * p' < a * q + b * q' := by
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        linarith
      · have := mul_lt_mul_of_pos_left h ha
        have := mul_le_mul_of_nonneg_left h'.le hb
        linarith
    exact ⟨⟨hI h1 h1' ha hb hab, hI h2 h2' ha hb hab, hI h3 h3' ha hb hab, hI h4 h4' ha hb hab⟩,
      lt h5 h5', lt h6 h6', lt h7 h7'⟩
  have cf : ContinuousOn f I := fun x hx => (H.df x hx).continuousWithinAt
  have cg : ContinuousOn g I := fun x hx => (H.dg x hx).continuousWithinAt
  have m1 : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ => p.1) S I := fun p hp => hp.1.1
  have m2 : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) S I := fun p hp => hp.1.2.1
  have m3 : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) S I := fun p hp => hp.1.2.2.1
  have m4 : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) S I := fun p hp => hp.1.2.2.2
  have f1 := cf.comp (by fun_prop) m1
  have f2 := cf.comp (by fun_prop) m2
  have f3 := cf.comp (by fun_prop) m3
  have f4 := cf.comp (by fun_prop) m4
  have g1 := cg.comp (by fun_prop) m1
  have g2 := cg.comp (by fun_prop) m2
  have g3 := cg.comp (by fun_prop) m3
  have g4 := cg.comp (by fun_prop) m4
  simp only [Function.comp_def] at f1 f2 f3 f4 g1 g2 g3 g4
  obtain ⟨ε, hε, h⟩ := exists_sign hS.isPreconnected
    (D := fun p => vol (crv α β γ f g p.1) (crv α β γ f g p.2.1) (crv α β γ f g p.2.2.1)
      (crv α β γ f g p.2.2.2))
    (by simp only [vol_crv]; fun_prop)
    (fun p hp => H.vol_ne_zero hα hβ hγ hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2 hp.2.1 hp.2.2.1
      hp.2.2.2)
  exact ⟨ε, hε, fun x hx y hy z hz u hu h1 h2 h3 =>
    h (x, y, z, u) ⟨⟨hx, hy, hz, hu⟩, h1, h2, h3⟩⟩

/-- The secant slope of `f` between `b` and `s`. -/
noncomputable def sl (f : ℝ → ℝ) (b s : ℝ) : ℝ := (f s - f b) / (s - b)

/-- Secant slopes from a fixed point are strictly monotone if the second derivative does not
vanish. -/
theorem exists_slope_sign (hI : I.OrdConnected) (df : ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x)
    (df₁ : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x) (h2 : ∀ x ∈ I, f₂ x ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ b ∈ I, ∀ x ∈ I, ∀ y ∈ I, x ≠ b → y ≠ b → x < y →
      0 < s * (sl f b y - sl f b x) := by
  have hc : Convex ℝ I := hI.convex
  have pos {φ φ₁ φ₂ : ℝ → ℝ} (d : ∀ x ∈ I, HasDerivWithinAt φ (φ₁ x) I x)
      (d1 : ∀ x ∈ I, HasDerivWithinAt φ₁ (φ₂ x) I x) (h : ∀ x ∈ I, 0 < φ₂ x) :
      ∀ b ∈ I, ∀ x ∈ I, ∀ y ∈ I, x ≠ b → y ≠ b → x < y → sl φ b x < sl φ b y := by
    have hm : StrictMonoOn φ₁ I := strictMonoOn_of_hasDerivWithinAt_pos hc
      (fun x hx => (d1 x hx).continuousWithinAt)
      (fun x hx => (d1 x (interior_subset hx)).mono interior_subset)
      (fun x hx => h x (interior_subset hx))
    have hφ : StrictConvexOn ℝ I φ := by
      refine StrictMonoOn.strictConvexOn_of_deriv hc
        (fun x hx => (d x hx).continuousWithinAt) ((hm.mono interior_subset).congr fun x hx => ?_)
      exact ((d x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)).deriv.symm
    exact fun b hb x hx y hy hxb hyb hxy => hφ.secant_strict_mono hb hx hy hxb hyb hxy
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hc df₁ h2 with h | h
  · refine ⟨-1, by norm_num, fun b hb x hx y hy hxb hyb hxy => ?_⟩
    have := pos (φ := fun x => -f x) (fun x hx => (df x hx).neg) (fun x hx => (df₁ x hx).neg)
      (fun x hx => neg_pos.2 (h x hx)) b hb x hx y hy hxb hyb hxy
    have e (s : ℝ) : sl (fun x => -f x) b s = -sl f b s := by unfold sl; ring
    rw [e, e] at this; linarith
  · exact ⟨1, one_ne_zero, fun b hb x hx y hy hxb hyb hxy => by
      have := pos df df₁ h b hb x hx y hy hxb hyb hxy
      linarith⟩

/-- Secant slopes do not change sign if the first derivative does not. -/
theorem slope_mul_slope_nonneg (hI : I.OrdConnected)
    (df : ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x)
    (h1 : (∀ x ∈ I, 0 ≤ f₁ x) ∨ (∀ x ∈ I, f₁ x ≤ 0)) {b x y : ℝ} (hb : b ∈ I) (hx : x ∈ I)
    (hy : y ∈ I) : 0 ≤ sl f b x * sl f b y := by
  have key {φ φ₁ : ℝ → ℝ} (d : ∀ x ∈ I, HasDerivWithinAt φ (φ₁ x) I x) (h : ∀ x ∈ I, 0 ≤ φ₁ x)
      {s : ℝ} (hs : s ∈ I) : 0 ≤ sl φ b s := by
    have hm : MonotoneOn φ I := monotoneOn_of_hasDerivWithinAt_nonneg hI.convex
      (fun x hx => (d x hx).continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).mono interior_subset)
      (fun x hx => h x (interior_subset hx))
    rcases le_total b s with hbs | hbs
    · exact div_nonneg (sub_nonneg.2 (hm hb hs hbs)) (sub_nonneg.2 hbs)
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hm hs hb hbs)) (sub_nonpos.2 hbs)
  rcases h1 with h | h
  · exact mul_nonneg (key df h hx) (key df h hy)
  · have e (s : ℝ) : sl (fun x => -f x) b s = -sl f b s := by unfold sl; ring
    have h' {s : ℝ} (hs : s ∈ I) := key (φ := fun x => -f x) (fun x hx => (df x hx).neg)
      (fun x hx => neg_nonneg.2 (h x hx)) hs
    have a1 := h' hx; have a2 := h' hy
    rw [e] at a1 a2
    nlinarith

end CyclicUnfolding
