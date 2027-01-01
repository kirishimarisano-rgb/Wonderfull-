module

public import CyclicUnfolding.Unfold
public import CyclicUnfolding.MonotoneFan
public import CyclicUnfolding.Chebyshev
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Theorem 2: unfolding of monotone convex curves

Let `γ x = (x, f x, g x)` on an interval, where `f'` and `g'` do not change sign, `f'' ≠ 0`,
`g'' ≠ 0` and `f'' g''' - f''' g'' ≠ 0`. Every polytope with vertices on `γ`, also after a diagonal
scaling and a linear isometry, unfolds to a simple net when it is cut along the curve order.
-/

@[expose] public section

open Real InnerProductGeometry Set
open scoped EuclideanGeometry

namespace CyclicUnfolding

/-! ### The two fan angles -/

section fans
variable {I : Set ℝ} {f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ} {α β γ : ℝ}

theorem crv_sub {b s : ℝ} (h : s ≠ b) :
    crv α β γ f g s - crv α β γ f g b = (s - b) • dir α β γ (sl f b s) (sl g b s) := by
  have : s - b ≠ 0 := sub_ne_zero.2 h
  ext i; fin_cases i <;> simp [crv, dir, sl] <;> field_simp

theorem vol_crv_eq {b x y z : ℝ} (hx : x ≠ b) (hy : y ≠ b) (hz : z ≠ b) :
    vol (crv α β γ f g b) (crv α β γ f g x) (crv α β γ f g y) (crv α β γ f g z) =
      (x - b) * (y - b) * (z - b) * det3 (dir α β γ (sl f b x) (sl g b x))
        (dir α β γ (sl f b y) (sl g b y)) (dir α β γ (sl f b z) (sl g b z)) := by
  unfold vol; rw [crv_sub hx, crv_sub hy, crv_sub hz, det3_smul]

/-- The fan at `b` over points of the curve that all lie on the same side of `b`. -/
theorem MonotoneECT.fan_lt_pi (H : MonotoneECT I f f₁ f₂ f₃ g g₁ g₂ g₃) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) {b : ℝ} (hb : b ∈ I) (m : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i ≤ m, y i ∈ I) (hyb : ∀ i ≤ m, y i ≠ b) (hmono : ∀ i j, i < j → j ≤ m → y i < y j)
    (hd : ∀ i j k, i < j → j < k → k ≤ m → 0 < ε * det3 (dir α β γ (sl f b (y i)) (sl g b (y i)))
      (dir α β γ (sl f b (y j)) (sl g b (y j))) (dir α β γ (sl f b (y k)) (sl g b (y k)))) :
    ∑ i ∈ Finset.range m, angle (dir α β γ (sl f b (y i)) (sl g b (y i)))
      (dir α β γ (sl f b (y (i + 1))) (sl g b (y (i + 1)))) < π := by
  obtain ⟨s, hs, hF⟩ := exists_slope_sign H.conn H.df H.df₁ H.f₂_ne
  obtain ⟨r, hr, hG⟩ := exists_slope_sign H.conn H.dg H.dg₁ H.g₂_ne
  exact monotone_chain_lt_pi hε hα hβ hγ hs hr m (fun i => sl f b (y i)) (fun i => sl g b (y i))
    (fun i j hij hj => hF b hb _ (hy i (by omega)) _ (hy j hj) (hyb i (by omega)) (hyb j hj)
      (hmono i j hij hj))
    (fun i j hij hj => hG b hb _ (hy i (by omega)) _ (hy j hj) (hyb i (by omega)) (hyb j hj)
      (hmono i j hij hj))
    (fun i j hi hj => slope_mul_slope_nonneg H.conn H.df H.mono_f hb (hy i hi) (hy j hj))
    (fun i j hi hj => slope_mul_slope_nonneg H.conn H.dg H.mono_g hb (hy i hi) (hy j hj)) hd

variable {n : ℕ} {x : ℕ → ℝ}

theorem MonotoneECT.unfolding (H : MonotoneECT I f f₁ f₂ f₃ g g₁ g₂ g₃) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) (hn : 3 ≤ n) (hx : ∀ i ≤ n, x i ∈ I) (hmono : StrictMonoOn x (Iic n)) :
    (∃ ε, Alternating n ε fun i => crv α β γ f g (x i)) ∧
    ∑ j ∈ Finset.Ico 1 n, ∠ (crv α β γ f g (x j)) (crv α β γ f g (x 0))
      (crv α β γ f g (x (j + 1))) < π ∧
    ∑ j ∈ Finset.range (n - 1), ∠ (crv α β γ f g (x j)) (crv α β γ f g (x n))
      (crv α β γ f g (x (j + 1))) < π := by
  obtain ⟨ε, hε, h⟩ := H.chebyshevCurve.exists_orientation hα hβ hγ
  have lt {i j : ℕ} (hij : i < j) (hj : j ≤ n) : x i < x j :=
    hmono (mem_Iic.2 (by omega)) (mem_Iic.2 hj) hij
  have hA : Alternating n ε fun i => crv α β γ f g (x i) := fun i j k l hij hjk hkl hl =>
    h _ (hx i (by omega)) _ (hx j (by omega)) _ (hx k (by omega)) _ (hx l hl)
      (lt hij (by omega)) (lt hjk (by omega)) (lt hkl hl)
  refine ⟨⟨ε, hA⟩, ?_, ?_⟩
  · -- all secants point to the right
    have p {i : ℕ} (hi : i + 1 ≤ n) : 0 < x (i + 1) - x 0 :=
      sub_pos.2 (lt (Nat.succ_pos i) hi)
    have key := H.fan_lt_pi hα hβ hγ hε (hx 0 (Nat.zero_le _)) (n - 1) (fun i => x (i + 1))
      (fun i hi => hx _ (by omega)) (fun i hi => (sub_pos.1 (p (by omega))).ne')
      (fun i j hij hj => lt (by omega) (by omega)) (fun i j k hij hjk hk => by
        have := hA 0 (i + 1) (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)
        rw [vol_crv_eq (sub_pos.1 (p (by omega))).ne' (sub_pos.1 (p (by omega))).ne'
          (sub_pos.1 (p (by omega))).ne'] at this
        refine (mul_pos_iff_of_pos_left (mul_pos (mul_pos (p (i := i) (by omega))
          (p (i := j) (by omega))) (p (i := k) (by omega)))).1 ?_
        linarith)
    rw [Finset.sum_Ico_eq_sum_range]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi => ?_) key
    rw [Finset.mem_range] at hi
    unfold EuclideanGeometry.angle
    rw [add_comm 1 i, vsub_eq_sub, vsub_eq_sub, crv_sub (sub_pos.1 (p (by omega))).ne',
      crv_sub (sub_pos.1 (p (by omega))).ne', angle_smul_left_of_pos _ _ (p (by omega)),
      angle_smul_right_of_pos _ _ (p (by omega))]
  · -- all secants point to the left
    have p {i : ℕ} (hi : i < n) : x i - x n < 0 := sub_neg.2 (lt hi le_rfl)
    have key := H.fan_lt_pi hα hβ hγ hε (hx n le_rfl) (n - 1) x
      (fun i hi => hx _ (by omega)) (fun i hi => (sub_neg.1 (p (by omega))).ne)
      (fun i j hij hj => lt hij (by omega)) (fun i j k hij hjk hk => by
        have := hA i j k n hij hjk (by omega) le_rfl
        rw [vol_front, vol_crv_eq (sub_neg.1 (p (by omega))).ne
          (sub_neg.1 (p (by omega))).ne (sub_neg.1 (p (by omega))).ne] at this
        refine (mul_pos_iff_of_pos_left (neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
          (p (i := i) (by omega)) (p (i := j) (by omega))) (p (i := k) (by omega))))).1 ?_
        linarith)
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi => ?_) key
    rw [Finset.mem_range] at hi
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, crv_sub (sub_neg.1 (p (by omega))).ne,
      crv_sub (sub_neg.1 (p (by omega))).ne, angle_smul_left_of_neg _ _ (p (by omega)),
      angle_smul_right_of_neg _ _ (p (by omega)), angle_neg_neg]

end fans

/-! ### Rigid motions -/

section isometry
variable {n : ℕ} {v : ℕ → E3} (e : E3 ≃ₗᵢ[ℝ] E3)

theorem isFacet_isometry {i j k : ℕ} : IsFacet n (fun i => e (v i)) i j k ↔ IsFacet n v i j k := by
  constructor
  · rintro ⟨f, m, h⟩
    exact ⟨f ∘ₗ e.toLinearEquiv.toLinearMap, m, h⟩
  · rintro ⟨f, m, h⟩
    refine ⟨f ∘ₗ e.symm.toLinearEquiv.toLinearMap, m, ?_⟩
    simpa using h

theorem isSimpleNet_isometry {P Q : ℕ → ℂ} (h : IsSimpleNet n v P Q) :
    IsSimpleNet n (fun i => e (v i)) P Q := by
  refine ⟨h.glue_zero, h.glue_last, ?_, ?_, h.lower_lower, h.upper_upper, h.lower_upper⟩
  · simpa only [e.dist_map] using h.lower_congr
  · simpa only [e.dist_map] using h.upper_congr

end isometry

/-! ### The theorem -/

/-- **The unfolding theorem for monotone convex curves** (Theorem 2 of the paper), with explicit
derivatives. -/
theorem monotone_ect_unfolding {I : Set ℝ} {f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ}
    (H : MonotoneECT I f f₁ f₂ f₃ g g₁ g₂ g₃) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : E3 ≃ₗᵢ[ℝ] E3) {n : ℕ} (hn : 3 ≤ n) {x : ℕ → ℝ} (hx : ∀ i ≤ n, x i ∈ I)
    (hmono : StrictMonoOn x (Iic n)) :
    (∀ i j k, i < j → j < k → k ≤ n →
      (IsFacet n (fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) i j k ↔
        (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
    frontier (convexHull ℝ ((fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) ''
      Iic n)) = fans n (fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) ∧
    ∃ P Q : ℕ → ℂ, IsSimpleNet n (fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) P Q := by
  obtain ⟨⟨ε, hA⟩, hL, hU⟩ := H.unfolding ha hb hc hn hx hmono
  obtain ⟨h1, h3, P, Q, h2⟩ := unfolding_of_alternating hn hA hL hU
  exact ⟨fun i j k hij hjk hk => (isFacet_isometry e).trans (h1 i j k hij hjk hk),
    frontier_eq_fans_isometry e h3, P, Q,
    isSimpleNet_isometry e h2⟩

/-- **The unfolding theorem for monotone convex curves** (Theorem 2 of the paper).

Let `f` and `g` be `C³` on an interval `I` such that `f'` and `g'` do not change sign and `f''`,
`g''` and `f'' g''' - f''' g''` have no zeros on `I`. Let `n ≥ 3`, `x 0 < … < x n` in `I`, let
`a, b, c ≠ 0`, and let `e` be a linear isometry (a change of the orthogonal coordinate system).
Consider the polytope with the vertices `e (a x i, b f (x i), c g (x i))`.

* Its facets are exactly the triangles `0, i, i + 1` and `i, i + 1, n`.
* Its surface is the union of these triangles.
* Cutting along the path `0, 1, …, n` unfolds these facets to a simple net. -/
theorem ect_curve_unfolding {I : Set ℝ} (hI : I.OrdConnected) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I) (hg : ContDiffOn ℝ 3 g I)
    (hf₁ : (∀ x ∈ I, 0 ≤ derivWithin f I x) ∨ (∀ x ∈ I, derivWithin f I x ≤ 0))
    (hg₁ : (∀ x ∈ I, 0 ≤ derivWithin g I x) ∨ (∀ x ∈ I, derivWithin g I x ≤ 0))
    (hf₂ : ∀ x ∈ I, iteratedDerivWithin 2 f I x ≠ 0)
    (hg₂ : ∀ x ∈ I, iteratedDerivWithin 2 g I x ≠ 0)
    (hW : ∀ x ∈ I, iteratedDerivWithin 2 f I x * iteratedDerivWithin 3 g I x -
      iteratedDerivWithin 3 f I x * iteratedDerivWithin 2 g I x ≠ 0)
    {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (e : E3 ≃ₗᵢ[ℝ] E3)
    {n : ℕ} (hn : 3 ≤ n) {x : ℕ → ℝ} (hx : ∀ i ≤ n, x i ∈ I) (hmono : StrictMonoOn x (Iic n)) :
    (∀ i j k, i < j → j < k → k ≤ n →
      (IsFacet n (fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) i j k ↔
        (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
    frontier (convexHull ℝ ((fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) ''
      Iic n)) = fans n (fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) ∧
    ∃ P Q : ℕ → ℂ, IsSimpleNet n (fun i => e !₂[a * x i, b * f (x i), c * g (x i)]) P Q := by
  have h01 : x 0 < x 1 := hmono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) one_pos
  have hu : UniqueDiffOn ℝ I := by
    refine uniqueDiffOn_convex hI.convex ⟨(x 0 + x 1) / 2, mem_interior.2 ⟨Ioo (x 0) (x 1), ?_,
      isOpen_Ioo, by constructor <;> linarith⟩⟩
    exact Ioo_subset_Icc_self.trans (hI.out (hx 0 (by omega)) (hx 1 (by omega)))
  have d {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ I) (m : ℕ) (hm : m < 3) (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (iteratedDerivWithin m φ I) (iteratedDerivWithin (m + 1) φ I s) I s := by
    rw [iteratedDerivWithin_succ]
    exact (hφ.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hu s hs).hasDerivWithinAt
  have d0 {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt φ (iteratedDerivWithin 1 φ I s) I s := by
    have := d hφ 0 (by norm_num) s hs
    rwa [iteratedDerivWithin_zero] at this
  refine monotone_ect_unfolding (f₁ := iteratedDerivWithin 1 f I) (f₂ := iteratedDerivWithin 2 f I)
    (f₃ := iteratedDerivWithin 3 f I) (g₁ := iteratedDerivWithin 1 g I)
    (g₂ := iteratedDerivWithin 2 g I) (g₃ := iteratedDerivWithin 3 g I)
    ⟨hI, d0 hf, d hf 1 (by norm_num), d hf 2 (by norm_num), d0 hg, d hg 1 (by norm_num),
      d hg 2 (by norm_num), ?_, ?_, hf₂, hg₂, hW⟩ ha hb hc e hn hx hmono
  · simpa only [iteratedDerivWithin_one] using hf₁
  · simpa only [iteratedDerivWithin_one] using hg₁

end CyclicUnfolding
