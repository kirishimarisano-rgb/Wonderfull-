module

public import CyclicUnfolding.Fan

/-!
# The facets of a cyclic polytope (Gale's evenness condition in dimension three)

A set of vertices spans a face exactly when some linear functional attains its maximum over all
vertices exactly on that set. We determine all three-element sets with this property, and show that
no functional is constant on four vertices, so that every facet is a triangle.
-/

@[expose] public section

namespace CyclicUnfolding

/-- `γ (t i), γ (t j), γ (t k)` are exactly the vertices, among `γ (t 0), …, γ (t n)`, at which
some linear functional is maximal. -/
def IsFacet (n : ℕ) (t : ℕ → ℝ) (i j k : ℕ) : Prop :=
  ∃ (f : E3 →ₗ[ℝ] ℝ) (m : ℝ), f (γ (t i)) = m ∧ f (γ (t j)) = m ∧ f (γ (t k)) = m ∧
    ∀ l ≤ n, l ≠ i → l ≠ j → l ≠ k → f (γ (t l)) < m

/-- A linear functional restricted to the moment curve is a cubic without constant term. -/
theorem functional_γ (f : E3 →ₗ[ℝ] ℝ) : ∃ A B C : ℝ, ∀ s, f (γ s) = A * s + B * s ^ 2 + C * s ^ 3 := by
  refine ⟨f !₂[1, 0, 0], f !₂[0, 1, 0], f !₂[0, 0, 1], fun s => ?_⟩
  have : γ s = s • (!₂[1, 0, 0] : E3) + s ^ 2 • (!₂[0, 1, 0] : E3) + s ^ 3 • (!₂[0, 0, 1] : E3) := by
    ext i; fin_cases i <;> simp [γ]
  rw [this, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- A functional that is equal to `m` at three points of the curve factors. -/
theorem functional_γ_factor (f : E3 →ₗ[ℝ] ℝ) {m x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hx : f (γ x) = m) (hy : f (γ y) = m) (hz : f (γ z) = m) :
    ∃ C : ℝ, ∀ s, f (γ s) - m = C * ((s - x) * (s - y) * (s - z)) := by
  obtain ⟨A, B, C, h⟩ := functional_γ f
  rw [h] at hx hy hz
  have e1 : A + B * (x + y) + C * (x ^ 2 + x * y + y ^ 2) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination hx - hy)
  have e2 : A + B * (x + z) + C * (x ^ 2 + x * z + z ^ 2) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxz) (by linear_combination hx - hz)
  have e3 : B + C * (x + y + z) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hyz) (by linear_combination e1 - e2)
  refine ⟨C, fun s => ?_⟩
  rw [h]
  linear_combination hx + (s - x) * e1 + (s - x) * (s - y) * e3

/-- Every cubic with prescribed roots is realised by a functional. -/
theorem exists_functional (C x y z : ℝ) : ∃ f : E3 →ₗ[ℝ] ℝ, ∃ m : ℝ, ∀ s,
    f (γ s) - m = C * ((s - x) * (s - y) * (s - z)) := by
  refine ⟨(innerₛₗ ℝ (!₂[C * (x * y + y * z + x * z), -C * (x + y + z), C] : E3)), C * (x * y * z),
    fun s => ?_⟩
  rw [innerₛₗ_apply_apply]
  unfold γ; rw [inner_vec]; ring

/-- No plane contains four points of the curve. -/
theorem not_coplanar (f : E3 →ₗ[ℝ] ℝ) (hf : f ≠ 0) {m x y z s : ℝ} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hsx : s ≠ x) (hsy : s ≠ y) (hsz : s ≠ z)
    (hx : f (γ x) = m) (hy : f (γ y) = m) (hz : f (γ z) = m) : f (γ s) ≠ m := by
  intro hs
  obtain ⟨C, h⟩ := functional_γ_factor f hxy hyz hxz hx hy hz
  have hC : C = 0 := by
    have := h s
    rw [hs, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hsx)
      (sub_ne_zero.2 hsy)) (sub_ne_zero.2 hsz))
  obtain ⟨A, B, D, h'⟩ := functional_γ f
  have hc (r : ℝ) : A * r + B * r ^ 2 + D * r ^ 3 = m := by
    have := h r; rw [hC, h'] at this; linarith
  have c0 := hc 0; have c1 := hc 1; have c2 := hc (-1); have c3 := hc 2
  have hA : A = 0 := by linarith
  have hB : B = 0 := by linarith
  have hD : D = 0 := by linarith
  refine hf (LinearMap.ext fun v => ?_)
  have hv : v = v 0 • (!₂[1, 0, 0] : E3) + v 1 • (!₂[0, 1, 0] : E3) + v 2 • (!₂[0, 0, 1] : E3) := by
    ext i; fin_cases i <;> simp
  have hcurve (r : ℝ) : f (γ r) = 0 := by rw [h', hA, hB, hD]; ring
  have g1 : γ 1 + γ (-1) = (2 : ℝ) • (!₂[0, 1, 0] : E3) := by
    ext i; fin_cases i <;> norm_num [γ]
  have g2 : γ 2 - (4 : ℝ) • (!₂[0, 1, 0] : E3) - (γ 1 - γ (-1)) = (6 : ℝ) • (!₂[0, 0, 1] : E3) := by
    ext i; fin_cases i <;> norm_num [γ]
  have g3 : γ 1 - (!₂[0, 1, 0] : E3) - (!₂[0, 0, 1] : E3) = !₂[1, 0, 0] := by
    ext i; fin_cases i <;> norm_num [γ]
  have f1 : f !₂[0, 1, 0] = 0 := by
    have := congrArg f g1; rw [map_add, hcurve, hcurve, map_smul, smul_eq_mul] at this; linarith
  have f2 : f !₂[0, 0, 1] = 0 := by
    have := congrArg f g2
    rw [map_sub, map_sub, map_sub, hcurve, hcurve, hcurve, map_smul, map_smul, f1, smul_eq_mul,
      smul_eq_mul] at this; linarith
  have f3 : f !₂[1, 0, 0] = 0 := by
    have := congrArg f g3; rw [map_sub, map_sub, hcurve, f1, f2] at this; linarith
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, f1, f2, f3]; simp

/-- **Gale's evenness condition in dimension three.** The facets of the cyclic polytope with
vertices `γ (t 0), …, γ (t n)` are the triangles `0, j, j + 1` (lower fan) and `i, i + 1, n`
(upper fan). -/
theorem isFacet_iff {n : ℕ} (hn : 3 ≤ n) {t : ℕ → ℝ} (ht : StrictMonoOn t (Set.Iic n))
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hkn : k ≤ n) :
    IsFacet n t i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1) := by
  have lt {a b : ℕ} (hab : a < b) (hb : b ≤ n) : t a < t b :=
    ht (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hb) hab
  have tij := lt hij (by omega)
  have tjk := lt hjk hkn
  constructor
  · rintro ⟨f, m, hi, hj, hk, hl⟩
    obtain ⟨C, h⟩ := functional_γ_factor f tij.ne tjk.ne (tij.trans tjk).ne hi hj hk
    have hl' (l : ℕ) (h1 : l ≤ n) (h2 : l ≠ i) (h3 : l ≠ j) (h4 : l ≠ k) :
        C * ((t l - t i) * (t l - t j) * (t l - t k)) < 0 := by
      rw [← h]; linarith [hl l h1 h2 h3 h4]
    rcases le_total C 0 with hC | hC
    · left
      constructor
      · by_contra h0
        have a1 := lt (show 0 < i by omega) (by omega)
        have := hl' 0 (by omega) (by omega) (by omega) (by omega)
        have p : 0 < (t i - t 0) * (t j - t 0) * (t k - t 0) := by
          have : 0 < t i - t 0 := by linarith
          have : 0 < t j - t 0 := by linarith
          have : 0 < t k - t 0 := by linarith
          positivity
        nlinarith
      · by_contra h0
        have a1 := lt (show j < j + 1 by omega) (by omega)
        have a2 := lt (show j + 1 < k by omega) (by omega)
        have := hl' (j + 1) (by omega) (by omega) (by omega) (by omega)
        have p : 0 < (t (j + 1) - t i) * (t (j + 1) - t j) * (t k - t (j + 1)) := by
          have : 0 < t (j + 1) - t i := by linarith
          have : 0 < t (j + 1) - t j := by linarith
          have : 0 < t k - t (j + 1) := by linarith
          positivity
        nlinarith
    · right
      constructor
      · by_contra h0
        have a1 := lt (show k < n by omega) le_rfl
        have := hl' n le_rfl (by omega) (by omega) (by omega)
        have p : 0 < (t n - t i) * (t n - t j) * (t n - t k) := by
          have : 0 < t n - t i := by linarith
          have : 0 < t n - t j := by linarith
          have : 0 < t n - t k := by linarith
          positivity
        nlinarith
      · by_contra h0
        have a1 := lt (show i < i + 1 by omega) (by omega)
        have a2 := lt (show i + 1 < j by omega) (by omega)
        have := hl' (i + 1) (by omega) (by omega) (by omega) (by omega)
        have p : 0 < (t (i + 1) - t i) * (t j - t (i + 1)) * (t k - t (i + 1)) := by
          have : 0 < t (i + 1) - t i := by linarith
          have : 0 < t j - t (i + 1) := by linarith
          have : 0 < t k - t (i + 1) := by linarith
          positivity
        nlinarith
  · have finish (C : ℝ) (hC : ∀ l ≤ n, l ≠ i → l ≠ j → l ≠ k →
        C * ((t l - t i) * (t l - t j) * (t l - t k)) < 0) : IsFacet n t i j k := by
      obtain ⟨f, m, h⟩ := exists_functional C (t i) (t j) (t k)
      refine ⟨f, m, ?_, ?_, ?_, fun l h1 h2 h3 h4 => ?_⟩
      · have := h (t i); rw [sub_self] at this; linarith
      · have := h (t j); rw [sub_self (t j)] at this; linarith
      · have := h (t k); rw [sub_self (t k)] at this; linarith
      · have := hC l h1 h2 h3 h4; rw [← h] at this; linarith
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine finish (-1) fun l h1 h2 h3 h4 => ?_
      have b0 : 0 < t l - t 0 := by linarith [lt (show 0 < l by omega) h1]
      have b1 : 0 < (t l - t j) * (t l - t (j + 1)) := by
        rcases Nat.lt_or_ge l j with h | h
        · have := lt h (by omega); exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have := lt (show j + 1 < l by omega) h1; exact mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos b0 b1]
    · refine finish 1 fun l h1 h2 h3 h4 => ?_
      have b0 : 0 < t k - t l := by linarith [lt (show l < k by omega) le_rfl]
      have b1 : 0 < (t l - t i) * (t l - t (i + 1)) := by
        rcases Nat.lt_or_ge l i with h | h
        · have := lt h (by omega); exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have := lt (show i + 1 < l by omega) (by omega)
          exact mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos b0 b1]

end CyclicUnfolding
