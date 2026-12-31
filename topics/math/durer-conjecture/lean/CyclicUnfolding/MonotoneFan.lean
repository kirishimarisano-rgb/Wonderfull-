module

public import CyclicUnfolding.ConvexChain

/-!
# Fans whose directions form a monotone convex chain

The directions `(a, b * F i, c * G i)` lie in a plane. If `F` and `G` are strictly monotone and do
not change sign, and the directions form a convex chain, then the sum of the angles is less than
`π`: one of the two corners of the axis-parallel rectangle around the chain encloses it, and all
vectors involved have positive inner products.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

theorem angle_lt_pi_div_two {u v : E3} (h : 0 < inner ℝ u v) : angle u v < π / 2 := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  unfold angle
  rw [arccos_lt_pi_div_two]
  exact div_pos h (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv))

/-- The direction with slopes `F` and `G`. -/
noncomputable def dir (a b c F G : ℝ) : E3 := !₂[a, b * F, c * G]

theorem det3_dir (a b c F G F' G' F'' G'' : ℝ) :
    det3 (dir a b c F G) (dir a b c F' G') (dir a b c F'' G'') =
      a * b * c * ((F' - F) * (G'' - G) - (F'' - F) * (G' - G)) := by
  simp [det3, dir]; ring

theorem angle_dir_lt {a b c F G F' G' : ℝ} (ha : a ≠ 0) (hF : 0 ≤ F * F') (hG : 0 ≤ G * G') :
    angle (dir a b c F G) (dir a b c F' G') < π / 2 := by
  refine angle_lt_pi_div_two ?_
  unfold dir; rw [inner_vec]
  have h1 : 0 < a * a := mul_self_pos.2 ha
  have h2 := mul_nonneg (mul_self_nonneg b) hF
  have h3 := mul_nonneg (mul_self_nonneg c) hG
  nlinarith

theorem sign_aux {κ s r x y : ℝ} (h : 0 < κ * (s * r)) (hx : 0 < s * x) (hy : 0 < r * y) :
    0 < κ * (x * y) := by
  have h1 : 0 < (s * r) * (s * r) := mul_self_pos.2 (by rintro h0; simp [h0] at h)
  refine (mul_pos_iff_of_pos_right h1).1 ?_
  calc 0 < κ * (s * r) * ((s * x) * (r * y)) := mul_pos h (mul_pos hx hy)
    _ = _ := by ring

theorem monotone_chain_lt_pi {ε a b c s r : ℝ} (hε : ε ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0) (m : ℕ) (F G : ℕ → ℝ)
    (hF : ∀ i j, i < j → j ≤ m → 0 < s * (F j - F i))
    (hG : ∀ i j, i < j → j ≤ m → 0 < r * (G j - G i))
    (hF0 : ∀ i j, i ≤ m → j ≤ m → 0 ≤ F i * F j) (hG0 : ∀ i j, i ≤ m → j ≤ m → 0 ≤ G i * G j)
    (hd : ∀ i j k, i < j → j < k → k ≤ m → 0 < ε * det3 (dir a b c (F i) (G i))
      (dir a b c (F j) (G j)) (dir a b c (F k) (G k))) :
    ∑ i ∈ Finset.range m,
      angle (dir a b c (F i) (G i)) (dir a b c (F (i + 1)) (G (i + 1))) < π := by
  rcases m with _ | m
  · simpa using pi_pos
  have hκ : ε * (a * b * c) * (s * r) ≠ 0 := by positivity
  -- a corner of the rectangle that encloses the chain gives the bound
  have fin (f g : ℝ) (hf : f = F 0 ∨ f = F (m + 1)) (hg : g = G 0 ∨ g = G (m + 1))
      (h1 : ∀ i ≤ m, 0 < ε * (a * b * c) * ((f - F i) * (G (m + 1) - G i) -
        (F (m + 1) - F i) * (g - G i)))
      (h2 : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 < ε * (a * b * c) * ((f - F 0) * (G i - G 0) -
        (F i - F 0) * (g - G 0))) :
      ∑ i ∈ Finset.range (m + 1), angle (dir a b c (F i) (G i))
        (dir a b c (F (i + 1)) (G (i + 1))) < π := by
    have key := chain_le (ε := ε) m (fun i => dir a b c (F i) (G i)) (dir a b c f g)
      (fun i hi => by rw [det3_dir, ← mul_assoc]; exact h1 i hi)
      (fun i hi hi' => by rw [det3_dir, ← mul_assoc]; exact h2 i hi hi') hd
    have a1 : angle (dir a b c (F 0) (G 0)) (dir a b c f g) < π / 2 := by
      refine angle_dir_lt ha ?_ ?_
      · rcases hf with rfl | rfl <;> exact hF0 _ _ (by omega) (by omega)
      · rcases hg with rfl | rfl <;> exact hG0 _ _ (by omega) (by omega)
    have a2 : angle (dir a b c f g) (dir a b c (F (m + 1)) (G (m + 1))) < π / 2 := by
      refine angle_dir_lt ha ?_ ?_
      · rcases hf with rfl | rfl <;> exact hF0 _ _ (by omega) (by omega)
      · rcases hg with rfl | rfl <;> exact hG0 _ _ (by omega) (by omega)
    linarith
  rcases lt_or_gt_of_ne hκ with h | h
  · have h' : 0 < -(ε * (a * b * c)) * (s * r) := by linarith
    refine fin (F 0) (G (m + 1)) (Or.inl rfl) (Or.inr rfl) (fun i hi => ?_) (fun i hi hi' => ?_)
    · have := sign_aux h' (hF 0 (m + 1) (by omega) le_rfl) (hG i (m + 1) (by omega) le_rfl)
      linarith
    · have := sign_aux h' (hF 0 i (by omega) hi') (hG 0 (m + 1) (by omega) le_rfl)
      linarith
  · refine fin (F (m + 1)) (G 0) (Or.inr rfl) (Or.inl rfl) (fun i hi => ?_) (fun i hi hi' => ?_)
    · have := sign_aux h (hF i (m + 1) (by omega) le_rfl) (hG 0 (m + 1) (by omega) le_rfl)
      linarith
    · have := sign_aux h (hF 0 (m + 1) (by omega) le_rfl) (hG 0 i (by omega) hi')
      linarith

end CyclicUnfolding
