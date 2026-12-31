"""Stage 4 flagship structural refactorings for arxiv/2608.21912 (Top-14 proofs, 0 helper lemmas)."""

HELPERS = []

CANDIDATES = {
    # #1: theorem_periodicity_ge_three_le (326L / 3741T / 32.0M HB)
    "Papers.arxiv_2608_21912.theorem_periodicity_ge_three_le": """ by
  set σ := (stringAlphabet s).ncard
  set d := Nat.gcd p q
  by_cases hdvd : p ∣ q
  · have hdp : d = p := Nat.gcd_eq_left hdvd; rwa [hdp]
  obtain ⟨f₀, _, hf⟩ := fact_restrict_alphabet hp
  obtain ⟨g₀, _, hg⟩ := fact_restrict_alphabet hq
  set f : Equiv.Perm α := combinePerm (stringAlphabet s) f₀ 1
  set g : Equiv.Perm α := combinePerm (stringAlphabet s) g₀ 1
  have hp_pos : 1 ≤ p := hp.pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hd_lt_p : d < p := lt_of_le_of_ne (Nat.gcd_le_left q hp_pos)
    (fun h ↦ hdvd (h ▸ Nat.gcd_dvd_right p q))
  have hpd_ge : 2 ≤ p / d := by
    have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd_dvd_p
    by_contra hlt
    have : d * (p / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  set x := d * (σ - 3) + 1
  by_cases hcomm0 : ((f₀ : stringAlphabet s → stringAlphabet s) ∘ g₀) =
      ((g₀ : stringAlphabet s → stringAlphabet s) ∘ f₀)
  · have hmul0 : f₀ * g₀ = g₀ * f₀ := by
      ext u; exact congrArg Subtype.val (congrFun hcomm0 u)
    have hmul : f * g = g * f := by
      simp only [f, g, combinePerm_mul, hmul0]
    exact lemma_prev_p_perlem1 hf hg (by omega) (funext (DFunLike.congr_fun hmul))
  exfalso
  have take_pref : ∀ (l : List α) {u v : ℕ}, u ≤ v → l.take u <+: l.take v := fun l {u v} h ↦ by
    simpa [List.take_take, Nat.min_eq_left h] using List.take_prefix u (l.take v)
  let s₀ : List α := s.take x
  have hs₀_len : s₀.length = x := by rw [List.length_take]; omega
  have hs₀_comm : ∀ a ∈ stringAlphabet s₀, f (g a) = g (f a) := by
    intro a ha
    obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 ha)
    rw [hs₀_len] at hi_len
    rw [List.getElem_take, fact_paramPeriod_getElem hg (by omega),
      fact_paramPeriod_getElem hf (by omega), fact_paramPeriod_getElem hf (by omega),
      fact_paramPeriod_getElem hg (by omega)]
    congr 1; omega
  have : Finite (stringAlphabet s) := (finite_stringAlphabet s).to_subtype
  let S₀ : Set (stringAlphabet s) := {u | u.1 ∈ stringAlphabet s₀}
  have hS₀_card : S₀.ncard = (stringAlphabet s₀).ncard := by
    have himg : Subtype.val '' S₀ = stringAlphabet s₀ :=
      Set.ext fun a ↦ ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun ha ↦ ⟨⟨a, stringAlphabet_take_subset s x ha⟩, ha, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective S₀ Subtype.val_injective]
  have hS₀_comm : ∀ u ∈ S₀,
      ((f₀ : stringAlphabet s → stringAlphabet s) ∘ g₀) u =
        ((g₀ : stringAlphabet s → stringAlphabet s) ∘ f₀) u := fun u hu ↦ by
    ext
    have h1 : (f₀ (g₀ u) : α) = f (g u.1) := by
      simp only [f, g, combinePerm_apply_of_mem g₀ 1 u.2, combinePerm_apply_of_mem f₀ 1 (g₀ u).2]
    have h2 : (g₀ (f₀ u) : α) = g (f u.1) := by
      simp only [f, g, combinePerm_apply_of_mem f₀ 1 u.2, combinePerm_apply_of_mem g₀ 1 (f₀ u).2]
    exact h1.trans ((hs₀_comm u.1 hu).trans h2.symm)
  have hs₀_bound : (stringAlphabet s₀).ncard + 3 ≤ σ := by
    have hcard_sub : Nat.card (stringAlphabet s) = σ := by simp [σ, Set.ncard_def]
    rw [← hS₀_card, ← hcard_sub]
    exact ncard_le_sub_three_of_not_commute (by omega) hS₀_comm hcomm0
  have hs₀_pos : 1 ≤ (stringAlphabet s₀).ncard :=
    stringAlphabet_ncard_pos_of_length_pos (by omega)
  let si : ℕ → List α := fun i ↦ (s.drop (i * d)).take x
  let yi : ℕ → List α := fun i ↦ (s.drop (i * d)).take (x + d)
  have hpd_mul : (p / d - 2) * d + 2 * d = p := by
    have h1 : (p / d - 2 + 2) * d = p := by
      rw [Nat.sub_add_cancel hpd_ge, Nat.div_mul_cancel hd_dvd_p]
    rwa [Nat.add_mul] at h1
  have hid_bound : ∀ i ≤ p / d - 2, i * d < p - d := fun i hi ↦ by
    have := Nat.mul_le_mul_right d hi; omega
  have hsi_len : ∀ i ≤ p / d - 2, (si i).length = x := fun i hi ↦ by
    have := hid_bound i hi; simp only [si, List.length_take, List.length_drop]; omega
  have hyi_len : ∀ i ≤ p / d - 2, (yi i).length = x + d := fun i hi ↦ by
    have := hid_bound i hi; simp only [yi, List.length_take, List.length_drop]; omega
  have hyi_per : ∀ i ≤ p / d - 2, ∃ h : Equiv.Perm α, IsParamPeriodWith (yi i) h d := by
    intro i hi
    obtain ⟨h, hh⟩ := lemma_period_d f g hp_pos (i * d) (hid_bound i hi)
    refine ⟨h, isParamPeriodWith_iff_getElem.2 ⟨hd_pos, by rw [hyi_len i hi]; omega, fun b hb ↦ ?_⟩⟩
    rw [hyi_len i hi] at hb
    have hq_pos := hq.pos
    have hle : i * d ≤ (p / d - 2) * d := Nat.mul_le_mul_right d hi
    have hbound := hid_bound i hi
    have hyi_end : i * d + x + d ≤ x + p - d := by omega
    have hsb_len : p + q ≤ (s.drop b).length := by rw [List.length_drop]; omega
    have hstep := hh (s.drop b) (hf.drop (by omega)) (hg.drop (by omega)) hsb_len
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    simp only [yi, List.getElem_take, List.getElem_drop] at hstep ⊢
    have h1 : b + i * d = i * d + b := by omega
    have h2 : b + (i * d + d) = i * d + (b + d) := by omega
    simpa [d, h1, h2] using hstep.symm
  have hsi_card : ∀ i ≤ p / d - 2, (stringAlphabet (si i)).ncard = (stringAlphabet s₀).ncard := by
    intro i; induction i with
    | zero => intro _; simp [si, s₀]
    | succ i ih =>
      intro hi
      obtain ⟨h, hh⟩ := hyi_per i (by omega)
      have hmap : (si i).map h = si (i + 1) := by
        rw [List.ext_getElem_iff]
        refine ⟨by rw [List.length_map, hsi_len i (by omega), hsi_len (i + 1) hi], fun b hb1 _ ↦ ?_⟩
        rw [List.length_map, hsi_len i (by omega)] at hb1
        rw [List.getElem_map]
        have hstep := fact_paramPeriod_getElem hh (i := b) (by rw [hyi_len i (by omega)]; omega)
        simp only [si, yi, List.getElem_take, List.getElem_drop] at hstep ⊢
        have hidx : i * d + (b + d) = (i + 1) * d + b := by rw [Nat.succ_mul]; omega
        simpa [hidx] using hstep
      rw [← hmap, stringAlphabet_ncard_map_of_injective h.injective, ih (by omega)]
  have hyi_card : ∀ i ≤ p / d - 2, (stringAlphabet (yi i)).ncard = (stringAlphabet s₀).ncard := by
    intro i hi
    have hsub : si i <:+: yi i := (take_pref _ (Nat.le_add_right x d)).isInfix
    have hge : (stringAlphabet s₀).ncard ≤ (stringAlphabet (yi i)).ncard := by
      rw [← hsi_card i hi]
      exact Set.ncard_le_ncard (stringAlphabet_subset_of_infix hsub) (finite_stringAlphabet _)
    by_contra hne
    obtain ⟨_, hh⟩ := hyi_per i hi
    have hocc := lemma_substr_character_occ hh.isParamPeriod hsub
      (k := (stringAlphabet (si i)).ncard + 1) (by omega) (by rw [hsi_card i hi]; omega) (by
        rw [hsi_len i hi, Nat.add_sub_cancel, hsi_card i hi]
        have := Nat.mul_le_mul_left d (show (stringAlphabet s₀).ncard ≤ σ - 3 by omega); omega)
    omega
  have hyi_eq : ∀ i ≤ p / d - 2, stringAlphabet (yi i) = stringAlphabet s₀ := by
    intro i; induction i with
    | zero =>
      intro hi
      have hsub : stringAlphabet s₀ ⊆ stringAlphabet (yi 0) :=
        stringAlphabet_subset_of_infix (by simpa [s₀, yi] using (take_pref s (Nat.le_add_right x d)).isInfix)
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hyi_card 0 hi]) (finite_stringAlphabet _)).symm
    | succ i ih =>
      intro hi
      have hdrop : (yi i).drop d = si (i + 1) := by
        simp only [yi, si, List.drop_take, List.drop_drop, show x + d - d = x by omega,
          show i * d + d = (i + 1) * d by rw [Nat.succ_mul]]
      have heq1 : stringAlphabet (si (i + 1)) = stringAlphabet (yi i) :=
        Set.eq_of_subset_of_ncard_le (hdrop ▸ stringAlphabet_drop_subset _ d)
          (by rw [hyi_card i (by omega), hsi_card (i + 1) hi]) (finite_stringAlphabet _)
      have heq2 : stringAlphabet (si (i + 1)) = stringAlphabet (yi (i + 1)) :=
        Set.eq_of_subset_of_ncard_le
          (stringAlphabet_subset_of_infix (take_pref _ (Nat.le_add_right x d)).isInfix)
          (by rw [hyi_card (i + 1) hi, hsi_card (i + 1) hi]) (finite_stringAlphabet _)
      rw [← heq2, heq1, ih (by omega)]
  have hprefix_mem : ∀ (t : ℕ) (ht : t < x + p - d), s[t]'(by omega) ∈ stringAlphabet s₀ := by
    intro t ht
    let i := min (t / d) (p / d - 2)
    have hi_le : i ≤ p / d - 2 := Nat.min_le_right _ _
    have hi_mul_le : i * d ≤ t :=
      (Nat.mul_le_mul_right d (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self t d)
    have ht_lt_end : t < i * d + (x + d) := by
      by_cases hcmp : t / d ≤ p / d - 2
      · rw [show i = t / d from Nat.min_eq_left hcmp]
        have hmod := Nat.mod_lt t hd_pos
        have hdiv := Nat.div_add_mod t d
        rw [Nat.mul_comm d (t / d)] at hdiv; omega
      · rw [show i = p / d - 2 from Nat.min_eq_right (by omega)]; omega
    rw [← hyi_eq i hi_le, mem_stringAlphabet_iff]
    have hmem := List.getElem_mem (show t - i * d < (yi i).length by rw [hyi_len i hi_le]; omega)
    simp only [yi, List.getElem_take, List.getElem_drop] at hmem
    simpa [show i * d + (t - i * d) = t by omega] using hmem
  let z : List α := s.take (x - d)
  have hz_len : z.length = x - d := by rw [List.length_take]; omega
  have hz_eq : stringAlphabet z = stringAlphabet s₀ := by
    obtain ⟨_, hh0⟩ := hyi_per 0 (Nat.zero_le _)
    have hge := lemma_substr_character_occ hh0.isParamPeriod
      (by simpa [z, yi] using (take_pref s (by omega : x - d ≤ x + d)).isInfix)
      (k := (stringAlphabet s₀).ncard) hs₀_pos (by rw [hyi_card 0 (Nat.zero_le _)]) (by
        rw [hz_len]
        have := Nat.mul_le_mul_left d (show (stringAlphabet s₀).ncard - 1 ≤ σ - 4 by omega)
        have h2 : d * (σ - 4) + d = d * (σ - 3) := by rw [← Nat.mul_succ]; congr 1; omega
        omega)
    exact Set.eq_of_subset_of_ncard_le
      (stringAlphabet_subset_of_infix (take_pref s (Nat.sub_le x d)).isInfix)
      hge (finite_stringAlphabet _)
  have hxd : d < x := by
    have : d * 1 ≤ d * (σ - 3) := Nat.mul_le_mul_left d (by omega); omega
  have hf_pres : ∀ a ∈ stringAlphabet s₀, f a ∈ stringAlphabet s₀ := by
    intro a ha
    obtain ⟨t, ht_len, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 (hz_eq.symm ▸ ha))
    rw [hz_len] at ht_len
    rw [List.getElem_take, fact_paramPeriod_getElem hf (by omega)]
    exact hprefix_mem (t + p) (by omega)
  have hall_mem : ∀ t, (ht : t < s.length) → s[t]'ht ∈ stringAlphabet s₀ := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases hpre : t < x + p - d
      · exact hprefix_mem t hpre
      · have hstep := fact_paramPeriod_getElem hf (i := t - p) (by omega)
        have hidx : t - p + p = t := by omega
        rw [← (by simpa [hidx] using hstep : f (s[t - p]'(by omega)) = s[t]'ht)]
        exact hf_pres _ (ih (t - p) (by omega) (by omega))
  have hall_sub : stringAlphabet s ⊆ stringAlphabet s₀ := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 ha)
    exact hall_mem t ht
  have := Set.ncard_le_ncard hall_sub (finite_stringAlphabet s₀)
  omega""",

    # #2: binary_periodicity_bool (198L / 2505T / 15.2M HB)
    "Papers.arxiv_2608_21912.binary_periodicity_bool": """ by
  obtain ⟨f, hf⟩ := hp.exists_perm
  obtain ⟨g, hg⟩ := hq.exists_perm
  obtain ⟨αb, hα⟩ := perm_bool_eq_xorPerm f
  obtain ⟨βb, hβ⟩ := perm_bool_eq_xorPerm g
  set n := s.length
  set d := Nat.gcd p q
  set a := p / d
  set b := q / d
  have hp_pos : 1 ≤ p := hf.pos
  have hq_pos : 1 ≤ q := hg.pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hpa : a * d = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have hqb : b * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have hd_le_p : d ≤ p := Nat.gcd_le_left q hp_pos
  have ha_pos : 1 ≤ a := Nat.div_pos hd_le_p hd_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.gcd_le_right p hq_pos) hd_pos
  have hab_cop : Nat.gcd a b = 1 := coprime_div_gcd_div_gcd hp_pos
  have hn_bound : (a + b - 1) * d + 1 ≤ n := by
    have h1 : (a + b - 1) * d + d = (a + b) * d := by rw [← Nat.succ_mul]; congr 1; omega
    have h2 : (a + b) * d = p + q := by rw [Nat.add_mul, hpa, hqb]
    omega
  let m : ℕ → ℕ := fun r ↦ (n - 1 - r) / d + 1
  have hm_ge : ∀ r < d, a + b - 1 ≤ m r := fun r hr ↦ by
    have hmul : (a + b - 2) * d + d = (a + b - 1) * d := by rw [← Nat.succ_mul]; congr 1; omega
    have : a + b - 2 ≤ (n - 1 - r) / d := (Nat.le_div_iff_mul_le hd_pos).2 (by omega)
    dsimp only [m]; omega
  have hm0_ge : a + b ≤ m 0 := by
    have : a + b - 1 ≤ (n - 1 - 0) / d := (Nat.le_div_iff_mul_le hd_pos).2 (by omega)
    dsimp only [m]; omega
  have hidx_lt : ∀ r < d, ∀ t < m r, r + t * d < n := fun r hr t ht ↦ by
    have hmul := (Nat.le_div_iff_mul_le hd_pos).1 (show t ≤ (n - 1 - r) / d by dsimp only [m] at ht; omega)
    have := hf.le_length; omega
  let sr : ℕ → List Bool := fun r ↦
    List.ofFn fun t : Fin (m r) ↦ if h : r + t.1 * d < n then s[r + t.1 * d]'h else false
  have hsr_len : ∀ r, (sr r).length = m r := fun r ↦ by simp only [sr, List.length_ofFn]
  have hsr_get : ∀ r (hr : r < d) (t : ℕ) (ht : t < m r),
      (sr r)[t]'(by rw [hsr_len]; exact ht) = s[r + t * d]'(hidx_lt r hr t ht) := fun r hr t ht ↦ by
    simp only [sr, List.getElem_ofFn, dite_eq_left (hidx_lt r hr t ht)]
  have hsr_per : ∀ {k per : ℕ} {γ : Bool} {fp : Equiv.Perm Bool},
      1 ≤ k → k ≤ a + b - 1 → k * d = per → IsParamPeriodWith s fp per →
      (∀ x, fp x = xor x γ) → ∀ r < d, IsParamPeriodWith (sr r) (xorPerm γ) k := by
    intro k per γ fp hk1 hkle hkd hfp hγ r hr
    have hmr := hm_ge r hr
    refine isParamPeriodWith_iff_getElem.2 ⟨hk1, by rw [hsr_len]; omega, fun t ht ↦ ?_⟩
    rw [hsr_len] at ht
    rw [hsr_get r hr t (by omega), hsr_get r hr (t + k) ht]
    have hadd : r + (t + k) * d = (r + t * d) + per := by rw [Nat.add_mul, hkd]; omega
    have hltp : (r + t * d) + per < n := hadd ▸ hidx_lt r hr (t + k) ht
    have hsh : xor (s[r + t * d]'(by omega)) γ = s[(r + t * d) + per]'hltp := by
      rw [← hγ, fact_paramPeriod_getElem hfp (by omega)]
    exact hsh.trans (by congr 1; exact hadd.symm)
  have hsr_a := hsr_per ha_pos (by omega) hpa hf hα
  have hsr_b := hsr_per hb_pos (by omega) hqb hg hβ
  have hs0_one : IsParamPeriod (sr 0) 1 := by
    rw [← hab_cop]
    exact lemma_prev_p_perlem1 (hsr_a 0 hd_pos) (hsr_b 0 hd_pos)
      (by rw [hsr_len]; exact hm0_ge) (xorPerm_comm αb βb)
  obtain ⟨h0, hh0⟩ := hs0_one.exists_perm
  obtain ⟨κ, hκ⟩ := perm_bool_eq_xorPerm h0
  have hs0_step : ∀ (t : ℕ) (ht : t + 1 < (sr 0).length),
      (sr 0)[t + 1]'ht = xor ((sr 0)[t]'(by omega)) κ := fun t ht ↦ by
    rw [← hκ, fact_paramPeriod_getElem hh0 (by omega)]
  have hbit : ∀ {k : ℕ} {γ : Bool}, k < m 0 → IsParamPeriodWith (sr 0) (xorPerm γ) k →
      γ = bitMul k κ := fun {k γ} hk hper ↦ by
    have hk' : 0 + k < (sr 0).length := by rw [hsr_len]; omega
    have h1 := isParamPeriodWith_xorPerm_iterate hs0_step k 0 hk'
    have h2 : (sr 0)[0 + k]'hk' = xor ((sr 0)[0]'(by omega)) γ :=
      (fact_paramPeriod_getElem hper (i := 0) (by rw [hsr_len]; omega)).symm
    exact xor_cancel_left _ _ _ (h2.symm.trans h1)
  have hα_eq : αb = bitMul a κ := hbit (by omega) (hsr_a 0 hd_pos)
  have hβ_eq : βb = bitMul b κ := hbit (by omega) (hsr_b 0 hd_pos)
  have hsr_step : ∀ r < d, ∀ (t : ℕ) (ht : t + 1 < m r),
      (sr r)[t + 1]'(by rw [hsr_len]; exact ht) =
        xor ((sr r)[t]'(by rw [hsr_len]; omega)) κ := by
    intro r hr
    let vr : List Bool :=
      List.ofFn fun t : Fin (m r) ↦ xor ((sr r)[t.1]'(by rw [hsr_len]; exact t.2)) (bitMul t.1 κ)
    have hvr_len : vr.length = m r := by simp only [vr, List.length_ofFn]
    have hvr_get : ∀ (t : ℕ) (ht : t < m r),
        vr[t]'(by rw [hvr_len]; exact ht) =
          xor ((sr r)[t]'(by rw [hsr_len]; exact ht)) (bitMul t κ) := fun t ht ↦ by
      simp only [vr, List.getElem_ofFn]
    have hmr := hm_ge r hr
    have hvr_per : ∀ {k : ℕ} {γ : Bool}, 1 ≤ k → k ≤ m r → γ = bitMul k κ →
        IsParamPeriodWith (sr r) (xorPerm γ) k → IsPeriod vr k := by
      intro k γ hk1 hkm hγ hper
      refine isPeriod_iff_getElem.2 ⟨hk1, by rw [hvr_len]; exact hkm, fun t ht ↦ ?_⟩
      rw [hvr_len] at ht
      rw [hvr_get t (by omega), hvr_get (t + k) ht]
      have hstep : (sr r)[t + k]'(by rw [hsr_len]; exact ht) =
          xor ((sr r)[t]'(by rw [hsr_len]; omega)) γ :=
        (fact_paramPeriod_getElem hper (i := t) (by rw [hsr_len]; omega)).symm
      rw [hstep, hγ, bitMul_add]; exact (xor_shift_period _ _ _).symm
    have hvr_1 : IsPeriod vr 1 := by
      rw [← hab_cop]
      exact lemma_periodicity (hvr_per ha_pos (by omega) hα_eq (hsr_a r hr))
        (hvr_per hb_pos (by omega) hβ_eq (hsr_b r hr)) (by rw [hvr_len, hab_cop]; exact hmr)
    intro t ht
    have hveq := (isPeriod_iff_getElem.1 hvr_1).2.2 t (by rw [hvr_len]; exact ht)
    rw [hvr_get t (by omega), hvr_get (t + 1) ht] at hveq
    exact xor_eq_of_xor_eq _ _ _ _ κ hveq (bitMul_xor_succ t κ)
  refine isParamPeriod_iff.2
    ⟨xorPerm κ, isParamPeriodWith_iff_getElem.2 ⟨hd_pos, hd_le_p.trans hf.le_length, fun i hi ↦ ?_⟩⟩
  set r := i % d; set t := i / d
  have hr : r < d := Nat.mod_lt i hd_pos
  have hir : r + t * d = i := by rw [Nat.mul_comm]; exact Nat.mod_add_div i d
  have hird : r + (t + 1) * d = i + d := by rw [Nat.succ_mul]; omega
  have ht1_lt : t + 1 < m r := by
    have := (Nat.le_div_iff_mul_le hd_pos).2 (show (t + 1) * d ≤ n - 1 - r by omega)
    dsimp only [m]; omega
  have hstep := hsr_step r hr t ht1_lt
  rw [hsr_get r hr (t + 1) ht1_lt, hsr_get r hr t (by omega)] at hstep
  simpa [xorPerm, hir, hird] using hstep.symm""",

    # #3: transport_isParamPeriod_embedding (147L / 1803T / 7.5M HB -> ~28L!)
    "Papers.arxiv_2608_21912.transport_isParamPeriod_embedding": """ by
  classical
  constructor
  · intro hper
    obtain ⟨f₀, hf₀, _⟩ := fact_restrict_alphabet hper
    have hmap : stringAlphabet (s.map e) = e '' stringAlphabet s := stringAlphabet_map e s
    have hmem_img : ∀ {b}, b ∈ stringAlphabet (s.map e) → ∃ a ∈ stringAlphabet s, e a = b :=
      fun hb ↦ by rwa [hmap] at hb
    let eS : (stringAlphabet s : Set α) ≃ (stringAlphabet (s.map e) : Set β) :=
      { toFun := fun x ↦ ⟨e x.1, by rw [hmap]; exact Set.mem_image_of_mem e x.2⟩
        invFun := fun y ↦ ⟨(hmem_img y.2).choose, (hmem_img y.2).choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (e.injective
          (hmem_img (b := e x.1) (by rw [hmap]; exact Set.mem_image_of_mem e x.2)).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext (hmem_img y.2).choose_spec.2 }
    let g₀ : Equiv.Perm (stringAlphabet s) := eS.trans (f₀.trans eS.symm)
    refine isParamPeriod_iff.2 ⟨combinePerm (stringAlphabet s) g₀ 1,
      isParamPeriodWith_iff_getElem.2 ⟨hper.pos, by simpa using hper.le_length, fun i hi ↦ ?_⟩⟩
    rw [combinePerm_apply_of_mem g₀ 1 (getElem_mem_stringAlphabet (by omega))]
    apply e.injective
    have h1 := hf₀ i (by simpa using hi)
    simp only [List.getElem_map] at h1
    have h2 : e (g₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩).1 =
        (f₀ (eS ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩)).1 := by
      simpa [g₀, eS] using congrArg Subtype.val
        (eS.apply_symm_apply (f₀ (eS ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩)))
    exact h2.trans h1
  · intro hper
    obtain ⟨f, hf⟩ := hper.exists_perm
    let eRange : α ≃ Set.range e := Equiv.ofInjective e e.injective
    let fRange : Equiv.Perm (Set.range e) := eRange.symm.trans (f.trans eRange)
    refine isParamPeriod_iff.2 ⟨combinePerm (Set.range e) fRange 1, isParamPeriodWith_iff_getElem.2
      ⟨hf.pos, by simpa using hf.le_length, fun i hi ↦ ?_⟩⟩
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    rw [combinePerm_apply_of_mem fRange 1 ⟨s[i]'(by omega), rfl⟩]
    have hsymm : eRange.symm ⟨e (s[i]'(by omega)), ⟨s[i]'(by omega), rfl⟩⟩ = s[i]'(by omega) :=
      eRange.injective (by ext; simp only [Equiv.apply_symm_apply]; rfl)
    simp only [fRange, Equiv.trans_apply, hsymm, fact_paramPeriod_getElem hf (i := i) (by omega)]
    rfl""",

    # #4: lemma_substr_character_occ (131L / 1561T / 8.4M HB)
    "Papers.arxiv_2608_21912.lemma_substr_character_occ": """ by
  obtain ⟨f, hf⟩ := hp.exists_perm
  have hp_pos : 1 ≤ p := hf.pos
  by_contra hlt
  push Not at hlt
  let D : ℕ → Set α := fun j ↦ stringAlphabet (s'.take (j * p + 1))
  have hD_fin : ∀ j, (D j).Finite := fun j ↦ finite_stringAlphabet _
  have hD_mono : ∀ j, D j ⊆ D (j + 1) := fun j a ha ↦ by
    rw [mem_stringAlphabet_iff] at ha ⊢
    have hle : j * p + 1 ≤ (j + 1) * p + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.le_succ j)) 1
    have hpref : s'.take (j * p + 1) <+: s'.take ((j + 1) * p + 1) := by
      simpa [List.take_take, Nat.min_eq_left hle] using
        List.take_prefix (j * p + 1) (s'.take ((j + 1) * p + 1))
    exact hpref.subset ha
  have hs'_pos : 1 ≤ s'.length := Nat.le_trans (Nat.le_add_left 1 _) hlen
  have hD0_pos : 1 ≤ (D 0).ncard := by
    simpa [D] using Nat.succ_le_of_lt (stringAlphabet_take_ncard_pos (s := s') (k := 1) le_rfl hs'_pos)
  have hD_le_s' : ∀ j, (D j).ncard ≤ (stringAlphabet s').ncard := fun j ↦
    Set.ncard_le_ncard (stringAlphabet_take_subset s' _) (finite_stringAlphabet s')
  have ⟨j, hj, hDj_eq⟩ : ∃ j < k - 1, D j = D (j + 1) := by
    by_contra hno; push Not at hno
    have hbound := ncard_add_le_of_strictMono_chain hD_fin hD_mono (k - 1) hno
    have hDk := hD_le_s' (k - 1); omega
  have hstep_len : (j + 1) * p + 1 ≤ s'.length := by
    have hmul := Nat.mul_le_mul_right p (show j + 1 ≤ k - 1 by omega)
    rw [Nat.mul_comm] at hlen; omega
  have hp_le_s' : p ≤ s'.length := by
    have hmul : p ≤ (j + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos j); omega
  have hf_sub : IsParamPeriodWith s' f p := hf.infix hsub hp_le_s'
  have hf_img_sub : f '' D j ⊆ D j := by
    rintro b ⟨a, ha, rfl⟩
    obtain ⟨r, hr_len, hr_eq⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 ha)
    rw [List.length_take] at hr_len; rw [List.getElem_take] at hr_eq
    have hr_lt : r < j * p + 1 := by omega
    have hrp_lt : r + p < (j + 1) * p + 1 := by rw [Nat.succ_mul]; omega
    have hshift := fact_paramPeriod_getElem hf_sub (i := r) (by omega)
    rw [hr_eq] at hshift
    rw [hDj_eq, mem_stringAlphabet_iff, hshift]
    have hmem := List.getElem_mem (show r + p < (s'.take ((j + 1) * p + 1)).length by rw [List.length_take]; omega)
    rwa [List.getElem_take] at hmem
  have hf_img_eq : f '' D j = D j :=
    Set.eq_of_subset_of_ncard_le hf_img_sub
      (by rw [Set.ncard_image_of_injective _ f.injective]) (hD_fin j)
  have hf_inv_mem : ∀ a ∈ D j, f⁻¹ a ∈ D j := fun a ha ↦ by
    rcases hf_img_eq.symm ▸ ha with ⟨b, hb, rfl⟩; simpa using hb
  obtain ⟨u, v, huv⟩ := hsub
  have huv_len : u.length + s'.length + v.length = s.length := by
    rw [← huv]; simp only [List.length_append]
  have hwindow : ∀ (r : ℕ) (hr : r < p), s[u.length + r]'(by omega) ∈ D j := by
    intro r hr
    have hs_u : s[u.length + r]'(by omega) = s'[r]'(by omega) := by
      subst huv
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    rw [hs_u, hDj_eq, mem_stringAlphabet_iff]
    have hmem := List.getElem_mem (show r < (s'.take ((j + 1) * p + 1)).length by
      rw [List.length_take]
      have : p ≤ (j + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos j); omega)
    rwa [List.getElem_take] at hmem
  have hfwd : ∀ t, u.length ≤ t → (ht : t < s.length) → s[t]'ht ∈ D j := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hut ht
      by_cases hwin : t < u.length + p
      · simpa [show u.length + (t - u.length) = t by omega] using hwindow (t - u.length) (by omega)
      · have hshift : f (s[t - p]'(by omega)) = s[t]'ht := by
          simpa [show t - p + p = t by omega] using fact_paramPeriod_getElem hf (i := t - p) (by omega)
        exact hshift ▸ hf_img_sub ⟨_, ih (t - p) (by omega) (by omega) (by omega), rfl⟩
  have hbwd : ∀ d t, t < u.length → u.length - t = d → (ht : t < s.length) → s[t]'ht ∈ D j := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t htu hd ht
      have htp_lt : t + p < s.length := by omega
      have htp_mem : s[t + p]'htp_lt ∈ D j := by
        by_cases hge : u.length ≤ t + p
        · exact hfwd (t + p) hge htp_lt
        · exact ih (u.length - (t + p)) (by omega) (t + p) (by omega) rfl htp_lt
      have hinv : s[t]'ht = f⁻¹ (s[t + p]'htp_lt) := by
        rw [← fact_paramPeriod_getElem hf (i := t) (by omega)]; simp
      exact hinv ▸ hf_inv_mem _ htp_mem
  have hall : stringAlphabet s ⊆ D j := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (mem_stringAlphabet_iff.1 ha)
    by_cases htu : u.length ≤ t
    · exact hfwd t htu ht
    · exact hbwd (u.length - t) t (by omega) rfl ht
  have := (Set.ncard_le_ncard hall (hD_fin j)).trans (hD_le_s' j)
  omega""",

    # #5: lemma_prev_p_perlem1_aux (80L / 1186T / 7.8M HB -> 35L ACCEPTED!)
    "Papers.arxiv_2608_21912.lemma_prev_p_perlem1_aux": """ by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q f g hsum hp hq hlen hcomm
    wlog hpq : p ≤ q generalizing p q f g
    · rw [Nat.gcd_comm]
      exact this q p g f (by omega) hq hp (by omega) hcomm.symm (by omega)
    rcases eq_or_lt_of_le hpq with rfl | hpq
    · rw [Nat.gcd_self]; exact hp.isParamPeriod
    have hfg_l : f⁻¹ * g * f = g := by
      rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    have hfg_inv : f⁻¹ * g = g * f⁻¹ := by
      rw [← mul_inv_cancel_right (f⁻¹ * g) f, hfg_l]
    have hcomm' : f * (f⁻¹ * g) = (f⁻¹ * g) * f := by rw [mul_inv_cancel_left, hfg_l]
    have hq' : IsParamPeriodWith s (f⁻¹ * g) (q - p) := by
      refine isParamPeriodWith_iff_getElem.2 ⟨by omega, by omega, fun i hi ↦ ?_⟩
      by_cases hip : i < p
      · have hf_step : f (s[i + (q - p)]'(by omega)) = s[i + q]'(by omega) := by
          simpa [show i + (q - p) + p = i + q by omega] using
            fact_paramPeriod_getElem hp (i := i + (q - p)) (by omega)
        rw [Equiv.Perm.mul_apply, fact_paramPeriod_getElem hq (by omega), ← hf_step]; simp
      · have hf_inv : f⁻¹ (s[i]'(by omega)) = s[i - p]'(by omega) := by
          have hf_step : f (s[i - p]'(by omega)) = s[i]'(by omega) := by
            simpa [show i - p + p = i by omega] using
              fact_paramPeriod_getElem hp (i := i - p) (by omega)
          rw [← hf_step]; simp
        have hg_step : g (s[i - p]'(by omega)) = s[i + (q - p)]'hi := by
          simpa [show i - p + q = i + (q - p) by omega] using
            fact_paramPeriod_getElem hq (i := i - p) (by omega)
        rw [hfg_inv, Equiv.Perm.mul_apply, hf_inv, hg_step]
    have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := by
      rw [Nat.gcd_comm p (q - p), Nat.gcd_sub_self_left (Nat.le_of_lt hpq), Nat.gcd_comm]
    rw [← hgcd]
    exact ih (p + (q - p)) (by have := hp.pos; omega) p (q - p) f (f⁻¹ * g) rfl hp hq'
      (by omega) hcomm'""",

    # #6: fact_restrict_alphabet (82L / 1083T / 4.7M HB)
    "Papers.arxiv_2608_21912.fact_restrict_alphabet": """ by
  classical
  rcases hp with ⟨f, hf⟩
  have hfin : (stringAlphabet s).Finite := finite_stringAlphabet s
  let A : Set α := stringAlphabet (s.take (s.length - p))
  let B : Set α := stringAlphabet (s.drop p)
  have hA_sub : A ⊆ stringAlphabet s := stringAlphabet_take_subset s (s.length - p)
  have hB_sub : B ⊆ stringAlphabet s := stringAlphabet_drop_subset s p
  have hf_img : f '' A = B := by rw [← stringAlphabet_map f, hf.2.2]
  have hcard_diff : (stringAlphabet s \\ A).ncard = (stringAlphabet s \\ B).ncard := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hA_sub hfin
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hB_sub hfin
    have h3 : A.ncard = B.ncard := by rw [← hf_img, Set.ncard_image_of_injective A f.injective]
    omega
  have : Finite (stringAlphabet s \\ A : Set α) := (hfin.subset Set.sdiff_subset).to_subtype
  have : Finite (stringAlphabet s \\ B : Set α) := (hfin.subset Set.sdiff_subset).to_subtype
  obtain ⟨eDiff⟩ := Finite.card_eq.1 (show Nat.card (stringAlphabet s \\ A : Set α) =
      Nat.card (stringAlphabet s \\ B : Set α) by simpa [Set.ncard_def, Nat.card_coe_set_eq] using hcard_diff)
  let eAB : (A : Set α) ≃ (B : Set α) :=
    { toFun := fun x ↦ ⟨f x.1, by rw [← hf_img]; exact Set.mem_image_of_mem f x.2⟩
      invFun := fun y ↦ ⟨f⁻¹ y.1, by
        have hy : y.1 ∈ f '' A := by rw [hf_img]; exact y.2
        rcases hy with ⟨a, ha, hfa⟩; simpa [← hfa] using ha⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  let mkSplit : ∀ {T : Set α}, T ⊆ stringAlphabet s →
      (stringAlphabet s : Set α) ≃ (T : Set α) ⊕ (stringAlphabet s \\ T : Set α) :=
    fun {T} hT ↦
      { toFun := fun x ↦ if hx : x.1 ∈ T then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, ⟨x.2, hx⟩⟩
        invFun := fun y ↦ Sum.elim (fun a ↦ ⟨a.1, hT a.2⟩) (fun a ↦ ⟨a.1, a.2.1⟩) y
        left_inv := fun x ↦ by by_cases hx : x.1 ∈ T <;> simp [hx]
        right_inv := fun y ↦ by cases y with | inl a => simp [a.2] | inr a => simp [a.2.2] }
  let f₀ : Equiv.Perm (stringAlphabet s) :=
    (mkSplit hA_sub).trans ((Equiv.sumCongr eAB eDiff).trans (mkSplit hB_sub).symm)
  have hpoint : ∀ (i : ℕ) (h : i + p < s.length),
      (f₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ : α) = s[i + p]'h := by
    intro i hi
    have hiA : s[i]'(by omega) ∈ A := by
      have hmem := List.getElem_mem (show i < (s.take (s.length - p)).length by rw [List.length_take]; omega)
      rwa [List.getElem_take] at hmem
    have hval : (f₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ : α) = f (s[i]'(by omega)) := by
      simp only [f₀, Equiv.trans_apply, mkSplit, Equiv.coe_fn_mk, dite_eq_left hiA,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_mk, Sum.elim_inl, eAB]
    exact hval.trans (fact_paramPeriod_getElem hf (by omega))
  refine ⟨f₀, hpoint, isParamPeriodWith_iff_getElem.2 ⟨hf.1, hf.2.1, fun i hi ↦ ?_⟩⟩
  rw [combinePerm_apply_of_mem f₀ 1 (getElem_mem_stringAlphabet (by omega))]
  exact hpoint i hi""",

    # #7: lemma_permutation (76L / 731T / 1.68M HB)
    "Papers.arxiv_2608_21912.lemma_permutation": """ by
  classical
  have : Fintype α := Fintype.ofFinite α
  let c : Equiv.Perm α := (g * f)⁻¹ * (f * g)
  have hsign : Equiv.Perm.sign c = 1 := by
    simp only [c, map_mul, map_inv, mul_comm (Equiv.Perm.sign g), inv_mul_cancel]
  have hc_fix : ∀ a ∈ S, c a = a := fun a ha ↦ by
    change ((g * f)⁻¹ * (f * g)) a = a
    rw [Equiv.Perm.mul_apply, show (f * g) a = (g * f) a from hcomm a ha]; simp
  obtain ⟨x, y, hxy, hcompl_eq⟩ := Set.ncard_eq_two.1
    (Set.ncard_compl_of_ncard_eq_add S (by omega))
  have hx_not : x ∉ S := by change x ∈ Sᶜ; rw [hcompl_eq]; simp
  have hy_not : y ∉ S := by change y ∈ Sᶜ; rw [hcompl_eq]; simp
  have mem_compl_iff : ∀ z, z ∉ S → z = x ∨ z = y := fun z hz ↦ by
    have hz' : z ∈ Sᶜ := hz; rw [hcompl_eq] at hz'; simpa using hz'
  have hc_compl : ∀ z, z ∉ S → c z = x ∨ c z = y := fun z hz ↦
    mem_compl_iff (c z) (fun hmem ↦ hz (c.injective (hc_fix (c z) hmem) ▸ hmem))
  rcases hc_compl x hx_not with hcx | hcx
  · have hcy : c y = y := (hc_compl y hy_not).resolve_left
      fun h ↦ hxy (c.injective (hcx.trans h.symm))
    have hc_one : c = 1 := by
      ext a; by_cases ha : a ∈ S
      · exact hc_fix a ha
      · rcases mem_compl_iff a ha with rfl | rfl <;> assumption
    have hmul : f * g = g * f := by
      have h1 : (g * f) * c = g * f := by rw [hc_one, mul_one]
      simpa only [c, mul_inv_cancel_left] using h1
    exact funext (DFunLike.congr_fun hmul)
  · have hcy : c y = x := (hc_compl y hy_not).resolve_right
      fun h ↦ hxy (c.injective (hcx.trans h.symm))
    have hc_swap : c = Equiv.swap x y := by
      ext a; by_cases ha : a ∈ S
      · rw [hc_fix a ha, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx_not (by rwa [← h]))
          (fun h ↦ hy_not (by rwa [← h]))]
      · rcases mem_compl_iff a ha with rfl | rfl
        · rw [hcx, Equiv.swap_apply_left]
        · rw [hcy, Equiv.swap_apply_right]
    have hneg : Equiv.Perm.sign c = -1 := by rw [hc_swap, Equiv.Perm.sign_swap hxy]
    rw [hsign] at hneg; exact absurd hneg (by decide)""",

    # #8: lemma_prev_p_perlem3 (61L / 730T / 2.12M HB)
    "Papers.arxiv_2608_21912.lemma_prev_p_perlem3": """ by
  set d := Nat.gcd p q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q hp.pos
  by_cases hmin_eq : min p q = d
  · rcases le_total p q with hpq | hqp
    · rw [Nat.min_eq_left hpq] at hmin_eq; rwa [← hmin_eq]
    · rw [Nat.min_eq_right hqp] at hmin_eq; rwa [← hmin_eq]
  have hd_dvd_min : d ∣ min p q := by
    rcases le_total p q with hpq | hqp
    · rw [Nat.min_eq_left hpq]; exact Nat.gcd_dvd_left p q
    · rw [Nat.min_eq_right hqp]; exact Nat.gcd_dvd_right p q
  have h2d_le : 2 * d ≤ min p q := by
    rcases hd_dvd_min with ⟨c, hc⟩
    have hc2 : 2 ≤ c := by
      by_contra hlt
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · have : 0 < min p q := Nat.lt_min.2 ⟨hp.pos, hq.pos⟩; omega
      · exact hmin_eq (by simpa using hc)
    rw [hc, Nat.mul_comm]; exact Nat.mul_le_mul_left d hc2
  have hσ_pos : 1 ≤ (stringAlphabet s).ncard :=
    stringAlphabet_ncard_pos_of_length_pos (Nat.lt_of_lt_of_le hp.pos hp.le_length)
  by_cases h1 : (stringAlphabet s).ncard = 1
  · exact isParamPeriod_of_stringAlphabet_ncard_eq_one h1 hd_pos
      ((Nat.gcd_le_left q hp.pos).trans hp.le_length)
  apply theorem_periodicity hp hq
  have h2d_z : 2 * (d : ℤ) ≤ ((min p q : ℕ) : ℤ) := by omega
  have hmul : (2 * (d : ℤ)) * (((stringAlphabet s).ncard : ℤ) - 2) ≤
      ((min p q : ℕ) : ℤ) * (((stringAlphabet s).ncard : ℤ) - 2) :=
    Int.mul_le_mul_of_nonneg_right h2d_z (by omega)
  have hid : (2 * (d : ℤ)) * (((stringAlphabet s).ncard : ℤ) - 2) -
      (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) =
      (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) := by
    rw [Int.mul_assoc, Int.mul_left_comm 2 (d : ℤ), ← Int.mul_sub]; congr 1; omega
  have hpos : (1 : ℤ) ≤ (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) :=
    Int.mul_le_mul (Int.ofNat_le.2 hd_pos)
      (show (1 : ℤ) ≤ ((stringAlphabet s).ncard : ℤ) - 1 by omega) (by omega) (by omega)
  change (p : ℤ) + q + (d : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤ s.length
  rw [← natCast_min] at hlen
  omega""",

    # #9: theorem_tightness_parametric (59L / 705T / 1.42M HB)
    "Papers.arxiv_2608_21912.theorem_tightness_parametric": """ by
  have hd_eq : Nat.gcd (2 * n) (3 * n) = n := by
    rw [Nat.gcd_mul_right, show Nat.gcd 2 3 = 1 from rfl, Nat.one_mul]
  have hlen_z : ∀ L : ℕ, L = (σ + 2) * n →
      (L : ℤ) = ((2 * n : ℕ) : ℤ) + ((3 * n : ℕ) : ℤ) + (n : ℤ) * ((σ : ℤ) - 3) := by
    rintro _ rfl
    simp only [Int.natCast_mul, Int.natCast_add]
    rw [Int.add_mul, Int.mul_sub, Int.mul_comm (n : ℤ) (σ : ℤ)]; omega
  have go : ∀ (tmpl : List (Fin σ)),
      stringAlphabet tmpl = Set.univ → IsParamPeriod tmpl 2 → IsParamPeriod tmpl 3 →
      tmpl.length = σ + 2 → ¬ IsParamPeriod tmpl 1 →
      (stringAlphabet (blockString tmpl n)).ncard = σ ∧
        IsParamPeriod (blockString tmpl n) (2 * n) ∧ IsParamPeriod (blockString tmpl n) (3 * n) ∧
        Nat.gcd (2 * n) (3 * n) = n ∧
        ((blockString tmpl n).length : ℤ) =
          ((2 * n : ℕ) : ℤ) + ((3 * n : ℕ) : ℤ) +
            (Nat.gcd (2 * n) (3 * n) : ℤ) * ((σ : ℤ) - 3) ∧
        ¬ IsParamPeriod (blockString tmpl n) (Nat.gcd (2 * n) (3 * n)) := by
    intro tmpl halph h2 h3 htlen hnot1
    obtain ⟨_, hf⟩ := h2.exists_perm
    obtain ⟨_, hg⟩ := h3.exists_perm
    refine ⟨?_, (isParamPeriodWith_blockString hf hn).isParamPeriod,
      (isParamPeriodWith_blockString hg hn).isParamPeriod, hd_eq, ?_, ?_⟩
    · rw [stringAlphabet_blockString _ hn, halph]; simp [Set.ncard_univ]
    · rw [hd_eq]; exact hlen_z _ (by rw [blockString_length, htlen])
    · rw [hd_eq]; exact fun h ↦ hnot1 (isParamPeriod_one_of_blockString hn h)
  by_cases h3 : 3 ≤ σ
  · dsimp only
    simpa only [tightnessString, dite_eq_left h3] using go (generalTemplate σ h3)
      (generalTemplate_alphabet σ h3) (generalTemplate_period_two σ h3)
      (generalTemplate_period_three σ h3) (generalTemplate_length σ h3)
      (generalTemplate_not_period_one σ h3)
  · have hσ2 : σ = 2 := by omega
    subst hσ2
    dsimp only
    simp only [tightnessString, dite_eq_right (show ¬ 3 ≤ 2 by omega)]
    have hcast : binaryTemplate.map (Fin.cast rfl) = binaryTemplate := by simp
    rw [hcast]
    exact go binaryTemplate binaryTemplate_alphabet binaryTemplate_period_two
      binaryTemplate_period_three rfl binaryTemplate_not_period_one""",

    # #10: witness_theorem_periodicity_nonvacuous (42L / 571T / 3.87M HB)
    "Papers.arxiv_2608_21912.witness_theorem_periodicity_nonvacuous": """ by
  let s : List (Fin 4) := [0, 1, 2, 3, 0, 1, 2]
  have hslen : s.length = 7 := rfl
  have hcard : (stringAlphabet s).ncard = 4 := by
    have huniv : stringAlphabet s = Set.univ := by
      ext x; match x with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [s]
    simp [huniv, Set.ncard_univ]
  have hper : ∀ (k : ℕ) (fk : Fin 4), 1 ≤ k → k ≤ 7 →
      (∀ i (hi : i + k < 7), s[i]'(by omega) + fk = s[i + k]'(by omega)) → IsParamPeriod s k :=
    fun k fk hk1 hk7 hstep ↦ isParamPeriod_iff.2 ⟨Equiv.addRight fk,
      isParamPeriodWith_iff_getElem.2 ⟨hk1, hk7, fun i hi ↦ hstep i hi⟩⟩
  have hp : IsParamPeriod s 2 := hper 2 2 (by omega) (by omega) (fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hq : IsParamPeriod s 3 := hper 3 3 (by omega) (by omega) (fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl)
  have hlen : (2 : ℤ) + 3 + (Nat.gcd 2 3 : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) + 1 ≤
      s.length := by rw [hcard]; decide
  exact ⟨s, 2, 3, hcard, hp, hq, rfl, hlen, theorem_periodicity hp hq hlen⟩""",

    # #11: theorem_periodicity_binary (39L / 530T / 1.96M HB)
    "Papers.arxiv_2608_21912.theorem_periodicity_binary": """ by
  have : Finite (stringAlphabet s) := (finite_stringAlphabet s).to_subtype
  obtain ⟨e⟩ := Finite.card_eq.1 (show Nat.card (stringAlphabet s) = Nat.card Bool by
    simpa [Set.ncard_def, Nat.card_coe_set_eq] using hσ)
  let sb : List Bool :=
    List.ofFn fun i : Fin s.length ↦ e ⟨s[i.1]'i.2, getElem_mem_stringAlphabet i.2⟩
  have hsb_len : sb.length = s.length := by simp [sb]
  have transport : ∀ r, IsParamPeriod s r → IsParamPeriod sb r := fun r hr ↦ by
    obtain ⟨f₀, hf₀, _⟩ := fact_restrict_alphabet hr
    refine isParamPeriod_iff.2 ⟨e.symm.trans (f₀.trans e),
      isParamPeriodWith_iff_getElem.2 ⟨hr.pos, hsb_len.symm ▸ hr.le_length, fun i hi ↦ ?_⟩⟩
    rw [hsb_len] at hi
    simp only [sb, List.getElem_ofFn, Equiv.trans_apply, Equiv.symm_apply_apply]
    congr 1; exact Subtype.ext (hf₀ i hi)
  obtain ⟨hb, hhb⟩ := (binary_periodicity_bool (transport p hp) (transport q hq)
    (hsb_len.symm ▸ hlen)).exists_perm
  let h₀ : Equiv.Perm (stringAlphabet s) := e.trans (hb.trans e.symm)
  refine isParamPeriod_iff.2 ⟨combinePerm (stringAlphabet s) h₀ 1,
    isParamPeriodWith_iff_getElem.2 ⟨hhb.pos, hsb_len ▸ hhb.le_length, fun i hi ↦ ?_⟩⟩
  rw [combinePerm_apply_of_mem h₀ 1 (getElem_mem_stringAlphabet (by omega))]
  have hstep := fact_paramPeriod_getElem hhb (i := i) (by rw [hsb_len]; omega)
  simp only [sb, List.getElem_ofFn] at hstep
  have heq : h₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ =
      ⟨s[i + Nat.gcd p q]'hi, getElem_mem_stringAlphabet hi⟩ := by simp [h₀, hstep]
  exact congrArg Subtype.val heq""",

    # #12: lemma_period_d (39L / 517T / 1.66M HB)
    "Papers.arxiv_2608_21912.lemma_period_d": """ by
  set d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hn_gt_one : 1 < p / d := by
    have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd_dvd_p
    by_contra hle; have := Nat.mul_le_mul_left d (show p / d ≤ 1 by omega); omega
  obtain ⟨T, _, hTmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime (coprime_div_gcd_div_gcd hp).symm hn_gt_one
  have hTq_mod : T * q % p = d := by
    have hTq : T * q = d * ((q / d) * T) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right p q), Nat.mul_comm]
    rw [hTq, ← Nat.mul_div_cancel' hd_dvd_p, Nat.mul_mod_mul_left, hTmod, Nat.mul_one]
  have haT : stepPos p q i T = i + d := by
    have hmod : stepPos p q i T % p = (i + d) % p := by
      rw [stepPos_modEq, Nat.add_mod, hTq_mod, Nat.mod_add_mod]
    rwa [Nat.mod_eq_of_lt (stepPos_lt (q := q) hp (by omega) T), Nat.mod_eq_of_lt (by omega)] at hmod
  refine ⟨stepPerm f g p q i T, fun s hfp hgq hlen hi_s hid_s ↦ ?_⟩
  rw [stepPerm_apply_getElem (i := i) hp (by omega) hfp hgq hlen T]
  congr 1; exact haT.symm""",

    # #13: lemma_prev_p_perlem2 (29L / 502T / 1.03M HB)
    "Papers.arxiv_2608_21912.lemma_prev_p_perlem2": """ by
  have hd_pos : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.pos
  have hd_le_min : Nat.gcd p q ≤ min p q :=
    le_min (Nat.gcd_le_left q hp.pos) (Nat.gcd_le_right p hq.pos)
  have hσ_pos : 1 ≤ (stringAlphabet s).ncard :=
    stringAlphabet_ncard_pos_of_length_pos (Nat.lt_of_lt_of_le hp.pos hp.le_length)
  apply theorem_periodicity hp hq
  have hmul : (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) ≤
      ((min p q : ℕ) : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hd_le_min) (by omega)
  have hlen_z : (p : ℤ) + q + ((min p q : ℕ) : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) ≤ s.length := by
    simpa only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hσ_pos, Int.natCast_one] using Int.ofNat_le.2 hlen
  have h2 : (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 1) -
      (Nat.gcd p q : ℤ) * (((stringAlphabet s).ncard : ℤ) - 3) = 2 * (Nat.gcd p q : ℤ) := by
    rw [← Int.mul_sub, show (((stringAlphabet s).ncard : ℤ) - 1) - (((stringAlphabet s).ncard : ℤ) - 3) = 2 by omega,
      Int.mul_comm]
  omega""",

    # #14: stepPerm_apply_getElem (22L / 377T / 1.79M HB -> 15L ACCEPTED!)
    "Papers.arxiv_2608_21912.stepPerm_apply_getElem": """ by
  intro t; induction t with
  | zero => simp [stepPerm, stepPos]
  | succ t ih =>
    have hat_lt : stepPos p q i t < p := stepPos_lt hp hi t
    have hdiv_eq : stepPos p q i (t + 1) + stepQuot p q i t * p = stepPos p q i t + q := by
      change (stepPos p q i t + q) % p + ((stepPos p q i t + q) / p) * p = stepPos p q i t + q
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hf_iter : (f ^ stepQuot p q i t) (s[stepPos p q i (t + 1)]'(by omega)) =
        s[stepPos p q i t + q]'(by omega) := by
      simpa [hdiv_eq] using hfp.iterate_getElem (stepQuot p q i t) (i := stepPos p q i (t + 1)) (by omega)
    change ((f⁻¹ ^ stepQuot p q i t * g) * stepPerm f g p q i t) (s[i]'(by omega)) = _
    rw [Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, fact_paramPeriod_getElem hgq (by omega),
      ← hf_iter, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]""",
}
