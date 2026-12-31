module

public import CyclicUnfolding.ConvexChain

/-!
# The facets of a cyclic polytope (Gale's evenness condition in dimension three)

A set of vertices spans a face exactly when some linear functional attains its maximum over all
vertices exactly on that set. We determine all three-element sets with this property for every
sequence of points whose ordered quadruples all have the same orientation, and show that no
functional is constant on four vertices, so that every facet is a triangle.
-/

@[expose] public section

namespace CyclicUnfolding

/-- `v i, v j, v k` are exactly the vertices, among `v 0, …, v n`, at which some linear functional
is maximal. -/
def IsFacet (n : ℕ) (v : ℕ → E3) (i j k : ℕ) : Prop :=
  ∃ (f : E3 →ₗ[ℝ] ℝ) (m : ℝ), f (v i) = m ∧ f (v j) = m ∧ f (v k) = m ∧
    ∀ l ≤ n, l ≠ i → l ≠ j → l ≠ k → f (v l) < m

/-- Six times the signed volume of a tetrahedron. -/
noncomputable def vol (a b c d : E3) : ℝ := det3 (b - a) (c - a) (d - a)

/-- All ordered quadruples of `v 0, …, v n` have the same orientation, given by the sign of `ε`. -/
def Alternating (n : ℕ) (ε : ℝ) (v : ℕ → E3) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l ≤ n → 0 < ε * vol (v i) (v j) (v k) (v l)

theorem vol_front (a b c d : E3) : vol b c d a = -vol a b c d := by
  simp only [vol, det3, PiLp.sub_apply]; ring

theorem vol_second (a b c d : E3) : vol a c d b = vol a b c d := by
  simp only [vol, det3, PiLp.sub_apply]; ring

theorem vol_third (a b c d : E3) : vol a b d c = -vol a b c d := by
  simp only [vol, det3, PiLp.sub_apply]; ring

/-- A functional that is constant on `a, b, c` is determined by its value at `d`. -/
theorem functional_vol (f : E3 →ₗ[ℝ] ℝ) {m : ℝ} {a b c d : E3} (ha : f a = m) (hb : f b = m)
    (hc : f c = m) (x : E3) : vol a b c d * (f x - m) = (f d - m) * vol a b c x := by
  have h := congrArg f (cramer (b - a) (c - a) (d - a) (x - a))
  simp only [map_add, map_smul, map_sub, ha, hb, hc, sub_self, smul_eq_mul, mul_zero, zero_add] at h
  unfold vol; linarith

/-- The functional of the plane through three points. -/
theorem exists_functional (C : ℝ) (a b c : E3) : ∃ f : E3 →ₗ[ℝ] ℝ, ∃ m : ℝ, ∀ x,
    f x - m = C * vol a b c x := by
  let f : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => C * det3 (b - a) (c - a) x
      map_add' := fun x y => by simp only [det3, PiLp.add_apply]; ring
      map_smul' := fun r x => by
        simp only [det3, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨f, f a, fun x => ?_⟩
  change C * det3 (b - a) (c - a) x - C * det3 (b - a) (c - a) a = _
  simp only [vol, det3, PiLp.sub_apply]; ring

/-- No plane contains four points in general position. -/
theorem not_coplanar_of_vol (f : E3 →ₗ[ℝ] ℝ) (hf : f ≠ 0) {m : ℝ} {a b c d : E3}
    (h : vol a b c d ≠ 0) (ha : f a = m) (hb : f b = m) (hc : f c = m) : f d ≠ m := by
  intro hd
  have h0 (x : E3) : f x = m := by
    have := functional_vol f (d := d) ha hb hc x
    rw [hd, sub_self, zero_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h)
  have hm : m = 0 := by rw [← h0 0, map_zero]
  exact hf (LinearMap.ext fun x => by rw [h0 x, hm, LinearMap.zero_apply])

/-- **Gale's evenness condition in dimension three.** The facets of the polytope with vertices
`v 0, …, v n` are the triangles `0, j, j + 1` (lower fan) and `i, i + 1, n` (upper fan). -/
theorem isFacet_iff {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} {v : ℕ → E3} (hv : Alternating n ε v)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hkn : k ≤ n) :
    IsFacet n v i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1) := by
  -- the orientation of a fourth vertex relative to `i, j, k`
  have s1 {l : ℕ} (h : l < i) : ε * vol (v i) (v j) (v k) (v l) < 0 := by
    have := hv l i j k h hij hjk hkn; rw [vol_front]; linarith
  have s2 {l : ℕ} (h : i < l) (h' : l < j) : 0 < ε * vol (v i) (v j) (v k) (v l) := by
    rw [vol_second]; exact hv i l j k h h' hjk hkn
  have s3 {l : ℕ} (h : j < l) (h' : l < k) : ε * vol (v i) (v j) (v k) (v l) < 0 := by
    have := hv i j l k hij h h' hkn; rw [vol_third]; linarith
  have s4 {l : ℕ} (h : k < l) (h' : l ≤ n) : 0 < ε * vol (v i) (v j) (v k) (v l) :=
    hv i j k l hij hjk h h'
  constructor
  · rintro ⟨f, m, hi, hj, hk, hl⟩
    -- two further vertices cannot lie on different sides of the face
    have side {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (h1 : ε * vol (v i) (v j) (v k) (v p) < 0)
        (h2 : 0 < ε * vol (v i) (v j) (v k) (v q)) : False := by
      have ne {r : ℕ} (h : ε * vol (v i) (v j) (v k) (v r) ≠ 0) : r ≠ i ∧ r ≠ j ∧ r ≠ k := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
          exact h (by simp only [vol, det3, PiLp.sub_apply]; ring)
      obtain ⟨p1, p2, p3⟩ := ne h1.ne
      obtain ⟨q1, q2, q3⟩ := ne h2.ne'
      have fp := hl p hp p1 p2 p3
      have fq := hl q hq q1 q2 q3
      have e := functional_vol f (d := v p) hi hj hk (v q)
      have e' : (ε * vol (v i) (v j) (v k) (v p)) * (f (v q) - m) =
          (f (v p) - m) * (ε * vol (v i) (v j) (v k) (v q)) := by linear_combination ε * e
      have a1 := mul_pos_of_neg_of_neg h1 (sub_neg.2 fq)
      have a2 := mul_neg_of_neg_of_pos (sub_neg.2 fp) h2
      linarith
    by_cases c1 : j = i + 1
    · by_cases c2 : k = n
      · exact Or.inr ⟨c2, c1⟩
      · left
        constructor
        · by_contra h0
          exact side (p := 0) (q := n) (by omega) le_rfl (s1 (by omega)) (s4 (by omega) le_rfl)
        · by_contra h0
          exact side (p := j + 1) (q := n) (by omega) le_rfl (s3 (by omega) (by omega))
            (s4 (by omega) le_rfl)
    · left
      constructor
      · by_contra h0
        exact side (p := 0) (q := i + 1) (by omega) (by omega) (s1 (by omega))
          (s2 (by omega) (by omega))
      · by_contra h0
        exact side (p := j + 1) (q := i + 1) (by omega) (by omega) (s3 (by omega) (by omega))
          (s2 (by omega) (by omega))
  · have finish (C : ℝ) (hC : ∀ l ≤ n, l ≠ i → l ≠ j → l ≠ k →
        C * vol (v i) (v j) (v k) (v l) < 0) : IsFacet n v i j k := by
      obtain ⟨f, m, h⟩ := exists_functional C (v i) (v j) (v k)
      refine ⟨f, m, ?_, ?_, ?_, fun l h1 h2 h3 h4 => ?_⟩
      · have := h (v i); simp only [vol, det3, PiLp.sub_apply] at this; linarith
      · have := h (v j); simp only [vol, det3, PiLp.sub_apply] at this; linarith
      · have := h (v k); simp only [vol, det3, PiLp.sub_apply] at this; linarith
      · have := hC l h1 h2 h3 h4; rw [← h] at this; linarith
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine finish (-ε) fun l h1 h2 h3 h4 => ?_
      rw [neg_mul]
      rcases Nat.lt_or_ge l j with h | h
      · exact neg_neg_of_pos (s2 (by omega) h)
      · exact neg_neg_of_pos (s4 (by omega) h1)
    · refine finish ε fun l h1 h2 h3 h4 => ?_
      rcases Nat.lt_or_ge l i with h | h
      · exact s1 h
      · exact s3 (by omega) (by omega)

end CyclicUnfolding
