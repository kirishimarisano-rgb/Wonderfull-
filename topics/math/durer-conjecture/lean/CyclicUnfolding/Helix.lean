module

public import CyclicUnfolding.Families
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Theorem 3: unfolding of half-turn helices

The vertices are `(R cos θ, R sin θ, c θ)` for parameters in an interval of length at most `π`.
Seen from the first vertex, the others lie on a convex chain. It is enclosed by the corner in the
horizontal direction that points from the first vertex to the axis of the helix. This gives the
bound `π / 2 + arctan (c π / (2 R))` for both fan angles.
-/

@[expose] public section

open Real InnerProductGeometry Set
open scoped EuclideanGeometry

namespace CyclicUnfolding

theorem angle_isometry (e : E3 ≃ₗᵢ[ℝ] E3) (u v : E3) : angle (e u) (e v) = angle u v :=
  e.toLinearIsometry.angle_map u v

/-- The circular helix of radius `R` and pitch `2 π c`. -/
noncomputable def helix (R c θ : ℝ) : E3 := !₂[R * cos θ, R * sin θ, c * θ]

/-- The helix in the frame whose first axis is the axis of the helix, turned by `m`. -/
theorem helix_eq (R c m θ : ℝ) : helix R c θ =
    helixFrame m (crv c R R (fun y => cos (y - m)) (fun y => sin (y - m)) θ) := by
  unfold helix crv
  rw [helixFrame_apply]
  have h1 : cos θ = cos (θ - m) * cos m - sin (θ - m) * sin m := by
    rw [← cos_add, sub_add_cancel]
  have h2 : sin θ = sin (θ - m) * cos m + cos (θ - m) * sin m := by
    rw [← sin_add, sub_add_cancel]
  exact vec_ext (by rw [h1]; ring) (by rw [h2]; ring) rfl

/-! ### Orientation -/

/-- `1, θ, cos θ, sin θ` form a Chebyshev system on a half turn. -/
theorem chebyshevCurve_helix (m : ℝ) : ChebyshevCurve (Icc (m - π / 2) (m + π / 2))
    (fun y => cos (y - m)) (fun y => -sin (y - m)) (fun y => -cos (y - m)) (fun y => sin (y - m))
    (fun y => sin (y - m)) (fun y => cos (y - m)) (fun y => -sin (y - m))
    (fun y => -cos (y - m)) := by
  have dc (s : ℝ) : HasDerivAt (fun y => cos (y - m)) (-sin (s - m)) s := by
    simpa using ((hasDerivAt_id s).sub_const m).cos
  have ds (s : ℝ) : HasDerivAt (fun y => sin (y - m)) (cos (s - m)) s := by
    simpa using ((hasDerivAt_id s).sub_const m).sin
  have dc' (s : ℝ) : HasDerivAt (fun y => -cos (y - m)) (sin (s - m)) s :=
    (dc s).neg.congr_deriv (neg_neg _)
  refine ⟨ordConnected_Icc, fun s _ => (dc s).hasDerivWithinAt,
    fun s _ => (ds s).neg.hasDerivWithinAt, fun s _ => (dc' s).hasDerivWithinAt,
    fun s _ => (ds s).hasDerivWithinAt, fun s _ => (dc s).hasDerivWithinAt,
    fun s _ => (ds s).neg.hasDerivWithinAt, fun s hs => ?_, fun s _ => ?_⟩
  · rw [interior_Icc] at hs
    exact (neg_neg_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩)).ne
  · have := sin_sq_add_cos_sq (s - m)
    exact ne_of_gt (by nlinarith)

/-- Ordered quadruples of points on a half turn are positively oriented. -/
theorem vol_helix_pos {R c m : ℝ} (hR : 0 < R) (hc : 0 < c) {x y z u : ℝ}
    (hx : m - π / 2 ≤ x) (hxy : x < y) (hyz : y < z) (hzu : z < u) (hu : u ≤ m + π / 2) :
    0 < vol (crv c R R (fun y => cos (y - m)) (fun y => sin (y - m)) x)
      (crv c R R (fun y => cos (y - m)) (fun y => sin (y - m)) y)
      (crv c R R (fun y => cos (y - m)) (fun y => sin (y - m)) z)
      (crv c R R (fun y => cos (y - m)) (fun y => sin (y - m)) u) := by
  have hπ := pi_pos
  obtain ⟨ε, _, h⟩ := (chebyshevCurve_helix m).exists_orientation hc.ne' hR.ne' hR.ne'
  -- the sign at one symmetric quadruple
  have h0 := h (m - π / 2) ⟨le_rfl, by linarith⟩ (m - π / 3) ⟨by linarith, by linarith⟩ (m + π / 3)
    ⟨by linarith, by linarith⟩ (m + π / 2) ⟨by linarith, le_rfl⟩ (by linarith) (by linarith)
    (by linarith)
  have hs : 0 < c * R * R * (π * (√3 / 2 - 2 / 3)) := by
    refine mul_pos (by positivity) (mul_pos hπ ?_)
    have : 4 / 3 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hε : 0 < ε := by
    refine (mul_pos_iff_of_pos_right hs).1 (lt_of_lt_of_eq h0 ?_)
    rw [vol_crv]
    have e1 : m - π / 2 - m = -(π / 2) := by ring
    have e2 : m - π / 3 - m = -(π / 3) := by ring
    simp only [e1, e2, add_sub_cancel_left, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two,
      cos_pi_div_three, sin_pi_div_three]
    ring
  have hI {s : ℝ} (h1 : x ≤ s) (h2 : s ≤ u) : s ∈ Icc (m - π / 2) (m + π / 2) :=
    ⟨by linarith, by linarith⟩
  exact (mul_pos_iff_of_pos_left hε).1 (h x (hI le_rfl (by linarith)) y (hI hxy.le (by linarith)) z
    (hI (by linarith) hzu.le) u (hI (by linarith) le_rfl) hxy hyz hzu)

/-! ### The fan angle -/

/-- The direction from the vertex at `b` to the vertex at `b + φ`. The coordinates are: along the
axis of the helix, along the horizontal tangent at `b`, and from the vertex at `b` horizontally to
the axis. The last coordinate direction, `N`, is the corner that encloses the chain. -/
noncomputable def hdir (R c φ : ℝ) : E3 := dir c R R (sin φ / φ) ((1 - cos φ) / φ)

theorem sl_cos (b s : ℝ) : sl (fun y => cos (y - (b + π / 2))) b s = sin (s - b) / (s - b) := by
  unfold sl; beta_reduce
  rw [show s - (b + π / 2) = s - b - π / 2 by ring, show b - (b + π / 2) = -(π / 2) by ring,
    cos_sub_pi_div_two, cos_neg, cos_pi_div_two, sub_zero]

theorem sl_sin (b s : ℝ) :
    sl (fun y => sin (y - (b + π / 2))) b s = (1 - cos (s - b)) / (s - b) := by
  unfold sl; beta_reduce
  rw [show s - (b + π / 2) = s - b - π / 2 by ring, show b - (b + π / 2) = -(π / 2) by ring,
    sin_sub_pi_div_two, sin_neg, sin_pi_div_two]
  congr 1; ring

theorem sinc_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ π) : sin y / y < sin x / x := by
  have := strictConcaveOn_sin_Icc.secant_strict_mono (a := 0) ⟨le_rfl, pi_pos.le⟩
    ⟨hx.le, by linarith⟩ ⟨by linarith, hy⟩ hx.ne' (by linarith) hxy
  simpa using this

theorem angle_hdir_inward_lt {R c φ : ℝ} (hR : 0 < R) (h0 : 0 < φ) (h1 : φ ≤ π) :
    angle (hdir R c φ) N < π / 2 := by
  refine angle_lt_pi_div_two ?_
  unfold hdir dir N; rw [inner_vec]
  have : cos φ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
    rwa [cos_zero] at this
  have : 0 < (1 - cos φ) / φ := div_pos (by linarith) h0
  have := mul_pos hR this
  linarith

theorem angle_inward_hdir_pi {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    angle N (hdir R c π) ≤ arctan (c * π / (2 * R)) := by
  have hπ := pi_pos
  have h : angle N (hdir R c π) ≤ acot ((c * π / (2 * R))⁻¹) := by
    refine angle_le_acot (R := c) N_ne_zero ?_ (by positivity) hc.le ?_ ?_
    · exact vec_ne_zero_of_fst hc.ne'
    · unfold hdir dir N; rw [inner_vec, inner_vec, inner_vec, sin_pi]
      exact le_of_eq (by ring)
    · unfold hdir dir N; rw [inner_vec, cos_pi]
      exact le_of_eq (by field_simp; ring)
  refine h.trans (le_of_eq ?_)
  unfold acot; rw [arctan_inv_of_pos (by positivity)]; ring

/-- The bound for a chain that ends at the angle `π`. -/
theorem helix_chain_lt {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (m : ℕ) (φ : ℕ → ℝ)
    (h0 : ∀ i ≤ m + 1, 0 < φ i) (hmono : ∀ i j, i < j → j ≤ m + 1 → φ i < φ j)
    (hend : φ (m + 1) = π) :
    ∑ i ∈ Finset.range (m + 1), angle (hdir R c (φ i)) (hdir R c (φ (i + 1))) <
      π / 2 + arctan (c * π / (2 * R)) := by
  have hle {i : ℕ} (hi : i ≤ m + 1) : φ i ≤ π := by
    rw [← hend]
    rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hmono i _ h le_rfl).le
  have corner (x y : ℝ) : det3 (hdir R c x) N (hdir R c y) = c * R * (sin x / x - sin y / y) := by
    simp [det3, hdir, dir, N]; ring
  have key := chain_le_of_det_pos m (fun i => hdir R c (φ i)) N
    (fun i hi => by
      rw [corner]
      exact mul_pos (mul_pos hc hR) (sub_pos.2 (sinc_lt (h0 i (by omega))
        (hmono i _ (by omega) le_rfl) (hle le_rfl))))
    (fun i hi hi' => by
      rw [corner]
      exact mul_pos (mul_pos hc hR) (sub_pos.2 (sinc_lt (h0 0 (by omega)) (hmono 0 i hi hi')
        (hle hi'))))
    (fun i j k hij hjk hk => by
      have a1 := h0 i (by omega)
      have a2 := hmono i j hij (by omega)
      have a3 := hmono j k hjk hk
      have a4 := hle hk
      have v := vol_helix_pos (m := 0 + π / 2) hR hc (x := 0) (by linarith) a1 a2 a3 (by linarith)
      rw [vol_crv_eq a1.ne' (a1.trans a2).ne' (a1.trans (a2.trans a3)).ne'] at v
      simp only [sl_cos, sl_sin, sub_zero] at v
      exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos a1 (a1.trans a2))
        (a1.trans (a2.trans a3)))).1 v)
  have b1 := angle_hdir_inward_lt (c := c) hR (h0 0 (by omega)) (hle (by omega))
  have b2 := angle_inward_hdir_pi hR hc
  simp only [hend] at key
  linarith

variable {n : ℕ} {R c : ℝ} {θ : ℕ → ℝ}

theorem angle_helix {b s r : ℝ} (hs : b < s) (hr : b < r) :
    ∠ (helix R c s) (helix R c b) (helix R c r) =
      angle (hdir R c (s - b)) (hdir R c (r - b)) := by
  rw [helix_eq R c (b + π / 2) s, helix_eq R c (b + π / 2) b, helix_eq R c (b + π / 2) r]
  unfold EuclideanGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, ← map_sub, ← map_sub, crv_sub hs.ne', crv_sub hr.ne',
    angle_isometry, angle_smul_left_of_pos _ _ (sub_pos.2 hs),
    angle_smul_right_of_pos _ _ (sub_pos.2 hr), sl_cos, sl_cos, sl_sin, sl_sin]
  rfl

/-- **Fan angle theorem for the helix, lower fan.** -/
theorem helix_lower_fan (hR : 0 < R) (hc : 0 < c) (hmono : StrictMonoOn θ (Iic n))
    (hspan : θ n - θ 0 ≤ π) :
    ∑ j ∈ Finset.Ico 1 n, ∠ (helix R c (θ j)) (helix R c (θ 0)) (helix R c (θ (j + 1))) <
      π / 2 + arctan (c * π / (2 * R)) := by
  have hπ := pi_pos
  have pos : 0 < π / 2 + arctan (c * π / (2 * R)) := by
    have := arctan_pos.2 (show 0 < c * π / (2 * R) by positivity); linarith
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rwa [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have lt {i j : ℕ} (hij : i < j) (hj : j ≤ m + 2) : θ i < θ j :=
    hmono (mem_Iic.2 (by omega)) (mem_Iic.2 hj) hij
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∑ k ∈ Finset.range (m + 2 - 1), ∠ (helix R c (θ (1 + k))) (helix R c (θ 0))
      (helix R c (θ (1 + k + 1))) = ∑ k ∈ Finset.range (m + 1),
        angle (hdir R c (θ (k + 1) - θ 0)) (hdir R c (θ (k + 1 + 1) - θ 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [add_comm 1 k, angle_helix (lt (by omega) (by omega)) (lt (by omega) (by omega))]
  rw [e]
  rcases hspan.eq_or_lt with h | h
  · exact helix_chain_lt hR hc m (fun k => θ (k + 1) - θ 0)
      (fun i hi => sub_pos.2 (lt (by omega) (by omega)))
      (fun i j hij hj => sub_lt_sub_right (lt (by omega) (by omega)) _) h
  · -- extend the chain to the angle `π`
    let φ : ℕ → ℝ := fun k => if k ≤ m + 1 then θ (k + 1) - θ 0 else π
    have φ1 {k : ℕ} (hk : k ≤ m + 1) : φ k = θ (k + 1) - θ 0 := ite_eq_left hk
    have φ2 : φ (m + 1 + 1) = π := ite_eq_right (by omega)
    have key := helix_chain_lt hR hc (m + 1) φ
      (fun i hi => by
        rcases hi.eq_or_lt with rfl | hi
        · rw [φ2]; exact hπ
        · rw [φ1 (by omega)]; exact sub_pos.2 (lt (by omega) (by omega)))
      (fun i j hij hj => by
        rcases hj.eq_or_lt with rfl | hj
        · rw [φ2, φ1 (by omega)]
          refine lt_of_le_of_lt ?_ h
          have := hmono.monotoneOn (mem_Iic.2 (show i + 1 ≤ m + 2 by omega)) (mem_Iic.2 le_rfl)
            (show i + 1 ≤ m + 2 by omega)
          linarith
        · rw [φ1 (by omega), φ1 (by omega)]
          exact sub_lt_sub_right (lt (by omega) (by omega)) _) φ2
    rw [Finset.sum_range_succ] at key
    have := angle_nonneg (hdir R c (φ (m + 1))) (hdir R c (φ (m + 1 + 1)))
    refine lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
      (lt_of_le_of_lt (le_add_of_nonneg_right this) key)
    rw [Finset.mem_range] at hk
    rw [φ1 (by omega), φ1 (by omega)]

/-- The half-turn `(x, y, z) ↦ (x, -y, -z)` maps the helix to itself. -/
theorem angle_helix_neg (s b r : ℝ) :
    ∠ (helix R c (-s)) (helix R c (-b)) (helix R c (-r)) =
      ∠ (helix R c s) (helix R c b) (helix R c r) := by
  have h (x y : ℝ) : inner ℝ (helix R c (-x) - helix R c (-b)) (helix R c (-y) - helix R c (-b)) =
      inner ℝ (helix R c x - helix R c b) (helix R c y - helix R c b) := by
    simp [helix, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hn (x : ℝ) : ‖helix R c (-x) - helix R c (-b)‖ = ‖helix R c x - helix R c b‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, h, hn, hn]

/-- **Fan angle theorem for the helix, upper fan.** -/
theorem helix_upper_fan (hR : 0 < R) (hc : 0 < c) (hmono : StrictMonoOn θ (Iic n))
    (hspan : θ n - θ 0 ≤ π) :
    ∑ j ∈ Finset.range (n - 1), ∠ (helix R c (θ j)) (helix R c (θ n)) (helix R c (θ (j + 1))) <
      π / 2 + arctan (c * π / (2 * R)) := by
  have key := helix_lower_fan (n := n) (θ := fun i => -θ (n - i)) hR hc
    (fun i hi j hj hij => neg_lt_neg (hmono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))
      (by rw [mem_Iic] at hi hj; omega)))
    (by simp only [Nat.sub_self, Nat.sub_zero]; linarith)
  refine lt_of_eq_of_lt ?_ key
  refine Finset.sum_nbij' (fun j => n - 1 - j) (fun j => n - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [angle_helix_neg, Nat.sub_zero, EuclideanGeometry.angle_comm,
      show n - (n - 1 - j) = j + 1 by omega, show n - (n - 1 - j + 1) = j by omega]

/-- The bound of the two fan angle theorems is less than `π`. -/
theorem helix_bound_lt_pi (R c : ℝ) : π / 2 + arctan (c * π / (2 * R)) < π := by
  linarith [arctan_lt_pi_div_two (c * π / (2 * R))]

/-! ### The theorem -/

/-- **The half-turn helix unfolding theorem** (Theorem 3 of the paper).

Let `R, c > 0`, `n ≥ 3` and `θ 0 < … < θ n` with `θ n - θ 0 ≤ π`. Consider the polytope with the
vertices `(R cos (θ i), R sin (θ i), c θ i)`.

* Its facets are exactly the triangles `0, i, i + 1` and `i, i + 1, n`.
* Its surface is the union of these triangles.
* Cutting along the path `0, 1, …, n` unfolds these facets to a simple net.

The bounds for the fan angles are `helix_lower_fan` and `helix_upper_fan`. -/
theorem half_turn_helix_unfolding (hR : 0 < R) (hc : 0 < c) (hn : 3 ≤ n)
    (hmono : StrictMonoOn θ (Iic n)) (hspan : θ n - θ 0 ≤ π) :
    (∀ i j k, i < j → j < k → k ≤ n →
      (IsFacet n (fun i => !₂[R * cos (θ i), R * sin (θ i), c * θ i]) i j k ↔
        (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
    frontier (convexHull ℝ ((fun i => !₂[R * cos (θ i), R * sin (θ i), c * θ i]) '' Iic n)) =
      fans n (fun i => !₂[R * cos (θ i), R * sin (θ i), c * θ i]) ∧
    ∃ P Q : ℕ → ℂ, IsSimpleNet n (fun i => !₂[R * cos (θ i), R * sin (θ i), c * θ i]) P Q := by
  have le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : θ i ≤ θ j :=
    hmono.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 hj) hij
  have lt {i j : ℕ} (hij : i < j) (hj : j ≤ n) : θ i < θ j :=
    hmono (mem_Iic.2 (by omega)) (mem_Iic.2 hj) hij
  let v : ℕ → E3 := fun i =>
    crv c R R (fun y => cos (y - (θ 0 + π / 2))) (fun y => sin (y - (θ 0 + π / 2))) (θ i)
  have hv (i : ℕ) : helix R c (θ i) = helixFrame (θ 0 + π / 2) (v i) := helix_eq _ _ _ _
  have hA : Alternating n 1 v := fun i j k l hij hjk hkl hl => by
    rw [one_mul]
    exact vol_helix_pos hR hc (by linarith [le (Nat.zero_le i) (by omega)]) (lt hij (by omega))
      (lt hjk (by omega)) (lt hkl hl) (by linarith [le hl le_rfl])
  have ang (i j k : ℕ) : ∠ (v i) (v j) (v k) =
      ∠ (helix R c (θ i)) (helix R c (θ j)) (helix R c (θ k)) := by
    unfold EuclideanGeometry.angle
    rw [hv, hv, hv, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, ← map_sub, ← map_sub,
      angle_isometry]
  have hB := helix_bound_lt_pi R c
  obtain ⟨h1, h3, P, Q, h2⟩ := unfolding_of_alternating hn hA
    (by simp only [ang]; exact (helix_lower_fan hR hc hmono hspan).trans hB)
    (by simp only [ang]; exact (helix_upper_fan hR hc hmono hspan).trans hB)
  have e : (fun i => !₂[R * cos (θ i), R * sin (θ i), c * θ i]) =
      fun i => helixFrame (θ 0 + π / 2) (v i) := funext hv
  rw [e]
  exact ⟨fun i j k hij hjk hk => (isFacet_isometry _).trans (h1 i j k hij hjk hk),
    frontier_eq_fans_isometry _ h3, P, Q,
    isSimpleNet_isometry _ h2⟩

end CyclicUnfolding
