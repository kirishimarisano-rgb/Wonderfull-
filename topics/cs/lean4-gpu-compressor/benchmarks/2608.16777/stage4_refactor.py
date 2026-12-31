"""Stage 4 flagship structural refactorings for arxiv/2608.16777 (Top-20 proofs, 0 helper lemmas)."""

HELPERS = []

CANDIDATES = {
    # #1 (52L / 892T)
    "Papers.arxiv_2608_16777.IsHeytingAllegoryWithArrows.up_eq_top_of_isIdeal": """ by
  set u : unit ⟶ unit := (⊤ : unit ⟶ A) ≫ Q ≫ (⊤ : B ⟶ unit)
  have hu_ne : u ≠ ⊥ := fun h0 ↦ hne <| by
    rw [← hQ, HeytingAllegory.top_eq_top_unit_comp hunit A A,
      HeytingAllegory.top_eq_top_unit_comp hunit B B]
    have hq : (⊤ : unit ⟶ A) ≫ Q ≫ (⊤ : B ⟶ unit) ≫ (⊤ : unit ⟶ B) =
        u ≫ (⊤ : unit ⟶ B) := by simp only [u, Category.assoc]
    simp only [Category.assoc, hq, h0, HeytingAllegory.bot_comp, HeytingAllegory.comp_bot]
  set X : A ⟶ unit := ((⊤ : A ⟶ A) ≫ Q) ≫ (⊤ : B ⟶ unit)
  have hQ_eq : Q = X ≫ ArrowOperations.down (⊤ : unit ⟶ B) := by
    rw [down_top unit unit B, ← hQ, HeytingAllegory.top_eq_top_unit_comp hunit B B]
    simp only [X, Category.assoc]
  have hX_eq : X = ArrowOperations.down (⊤ : A ⟶ unit) ≫ u := by
    rw [down_top unit A unit]
    simp only [X, u, HeytingAllegory.top_eq_top_unit_comp hunit A A, Category.assoc]
  have hX_inf : X ⊓ ((⊤ : A ⟶ B) ≫ (⊤ : B ⟶ unit)) = X :=
    inf_eq_left.mpr (HeytingAllegory.comp_mono_left le_top (⊤ : B ⟶ unit))
  have hu_inf : u ⊓ ((⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)) = u :=
    inf_eq_left.mpr (HeytingAllegory.comp_mono_right (⊤ : unit ⟶ A) le_top)
  have hU := isUniformObject_unit unit
  calc ArrowOperations.up Q
      = ArrowOperations.up (X ≫ ArrowOperations.down (⊤ : unit ⟶ B)) ⊓
          ((⊤ : A ⟶ unit) ≫ (⊤ : unit ⟶ B)) := by
            rw [← hQ_eq, ← HeytingAllegory.top_eq_top_unit_comp hunit A B, inf_top_eq]
    _ = ArrowOperations.up X ≫ (⊤ : unit ⟶ B) := by
          rw [up_comp_down hU hB X ⊤, hX_inf, down_top unit unit B]
    _ = (ArrowOperations.up (ArrowOperations.down (⊤ : A ⟶ unit) ≫ u) ⊓
          ((⊤ : A ⟶ unit) ≫ (⊤ : unit ⟶ unit))) ≫ (⊤ : unit ⟶ B) := by
            rw [← hX_eq, HeytingAllegory.top_comp_top_right, inf_top_eq]
    _ = (⊤ : A ⟶ B) := by
          rw [up_down_comp hA hU ⊤ u, down_top unit A unit, hu_inf,
            up_unit_eq_top (unit := unit) u hu_ne,
            HeytingAllegory.top_comp_top_right,
            ← HeytingAllegory.top_eq_top_unit_comp hunit A B]""",

    # #2 (43L / 640T)
    "Papers.arxiv_2608_16777.isLocallyUniform_and_arrows_iff": """ by
  classical
  refine ⟨fun ⟨hlu, harrows⟩ ↦ ⟨harrows.up_id,
      fun Q R' ↦ harrows.up_comp_down (hlu _) (hlu _) Q R',
      fun Q hQ hne ↦ @IsHeytingAllegoryWithArrows.up_eq_top_of_isIdeal R _ _ unit hunit
        harrows _ _ (hlu _) (hlu _) Q hQ hne⟩,
    fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  have harrows : IsHeytingAllegoryWithArrows unit :=
    { up_id := ha
      up_top := fun A B ↦ if h : (⊤ : A ⟶ B) = ⊥ then h ▸ ArrowOperations.up_bot A B
        else hc ⊤ (HeytingAllegory.isIdeal_top A B) h
      up_comp_down := fun _ _ Q R' ↦ hb Q R'
      up_unit_eq_top := fun Q hne ↦ hc Q (HeytingAllegory.isIdeal_of_unit hunit Q) hne }
  refine ⟨fun A v hv ↦ ?_, harrows⟩
  have hv_ne : v ≫ (⊤ : A ⟶ unit) ≠ ⊥ := fun h0 ↦ hv <| le_bot_iff.mp <| by
    refine (Category.comp_id v ▸ HeytingAllegory.comp_mono_right v (le_top : 𝟙 A ≤ ⊤)).trans_eq ?_
    rw [HeytingAllegory.top_eq_top_unit_comp hunit A A, ← Category.assoc, h0,
      HeytingAllegory.bot_comp]
  have hdown : ArrowOperations.down (⊤ : A ⟶ unit) = ⊤ :=
    @IsHeytingAllegoryWithArrows.down_top R _ _ unit harrows A unit
  calc ArrowOperations.up v ≫ (⊤ : A ⟶ unit)
      = ArrowOperations.up (v ⊓ ((⊤ : unit ⟶ unit) ≫ (⊤ : unit ⟶ A))) ≫
          ArrowOperations.down (⊤ : A ⟶ unit) := by
            rw [HeytingAllegory.top_comp_top_left, inf_top_eq, hdown]
    _ = ArrowOperations.up (v ≫ (⊤ : A ⟶ unit)) ⊓ ((⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)) := by
          rw [← hb v ⊤, hdown]
    _ = (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) := by
          rw [hc _ (HeytingAllegory.isIdeal_of_unit hunit _) hv_ne, top_inf_eq]""",

    # #3 (32L / 628T)
    "Papers.arxiv_2608_16777.HeytingAllegory.Ideal.toUnit_fromUnit_of_le": """ by
  ext
  refine le_antisymm ?_ ?_
  · calc (⊤ : unit ⟶ A) ≫ ((⊤ : A ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ B)) ≫ (⊤ : B ⟶ unit)
        = ((⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)) ≫ Z.1 ≫ ((⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit)) := by
          simp only [Category.assoc]
      _ ≤ (⊤ : unit ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ unit) :=
          le_trans (comp_mono_left le_top _) (comp_mono_right _ (comp_mono_right _ le_top))
      _ = Z.1 := Z.2
  · have hZ2 : Z.1 ≫ Z.1 = Z.1 := by rw [Z.2.comp_eq_inf Z.2, inf_idem]
    have hL : Z.1 ≤ (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) :=
      le_trans hZ (comp_mono_right (⊤ : unit ⟶ A) le_top)
    have hR : Z.1 ≤ (⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit) :=
      le_trans hZ (by change _ ≫ _ ≫ _ ≤ _; rw [← Category.assoc]; exact comp_mono_left le_top _)
    calc Z.1 = Z.1 ≫ Z.1 ≫ Z.1 := by rw [hZ2, hZ2]
      _ ≤ ((⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)) ≫ Z.1 ≫ ((⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit)) :=
          le_trans (comp_mono_left hL _) (comp_mono_right _ (comp_mono_right _ hR))
      _ = (⊤ : unit ⟶ A) ≫ ((⊤ : A ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ B)) ≫ (⊤ : B ⟶ unit) := by
          simp only [Category.assoc]""",

    # #4 (58L / 621T)
    "Papers.arxiv_2608_16777.RelObj.isUniformObject_relObj_iff": """ by
  refine ⟨fun hunif a ha ↦ ?_, fun hconst v hv ↦ ?_⟩
  · classical
    let v : relUnit.{u} H ⟶ X :=
      ⟨fun _ a' ↦ if a = a' then X.val a else ⊥,
        fun _ a' ↦ by dsimp only; split_ifs with h <;> simp [h]⟩
    have hv : v ≠ ⊥ := fun hbot ↦ by
      have h0 : v.1 ⟨⟩ a = ⊥ := congrFun (congrFun (congrArg Subtype.val hbot) ⟨⟩) a
      simp [v, ha] at h0
    have hcomp := congrFun (congrFun (congrArg Subtype.val (hunif v hv)) ⟨⟩) ⟨⟩
    rw [top_unit_comp_top_apply, up_eq_relUp, comp_apply] at hcomp
    refine Eq.trans ?_ hcomp
    refine le_antisymm ?_ (iSup_le fun a' ↦ ?_)
    · refine le_trans ?_ (le_iSup (fun a' ↦ (relUp v).1 ⟨⟩ a' ⊓ (⊤ : X ⟶ relUnit.{u} H).1 a' ⟨⟩) a)
      simp [relUp_apply, top_apply, v, relUnit, arrowUp_of_ne_bot ha]
    · simp only [relUp_apply, top_apply, v, relUnit, top_inf_eq, inf_top_eq]
      split_ifs with h
      · subst h; simp [arrowUp_of_ne_bot ha]
      · simp
  · ext ⟨⟩ ⟨⟩
    rw [top_unit_comp_top_apply, up_eq_relUp, comp_apply]
    simp only [relUp_apply, top_apply, relUnit, top_inf_eq, inf_top_eq]
    have ⟨a₀, ha₀⟩ : ∃ a : X.carrier, v.1 ⟨⟩ a ≠ ⊥ := by
      by_contra hall; push Not at hall; exact hv (hom_ext fun ⟨⟩ a ↦ hall a)
    have ha₀val : X.val a₀ ≠ ⊥ := fun hbot ↦
      ha₀ <| le_bot_iff.mp <| by simpa [hbot] using v.2 ⟨⟩ a₀
    refine le_antisymm (iSup_le fun a ↦ ?_) ?_
    · by_cases ha : X.val a = ⊥
      · simp [ha]
      · rw [hconst a ha]; exact inf_le_right
    · rw [← hconst a₀ ha₀val]
      refine le_trans ?_ (le_iSup (fun a ↦ arrowUp (X.val a) (v.1 ⟨⟩ a) ⊓ X.val a) a₀)
      rw [arrowUp_of_ne_bot ha₀, inf_idem]""",

    # #5 (40L / 559T)
    "Papers.arxiv_2608_16777.RelObj.relUp_comp_down": """ by
  rw [isUniformObject_relObj_iff] at hY hZ
  ext a c
  rw [inf_top_comp_top_apply, relUp_apply, comp_apply, arrowUp_inf,
    arrowUp_iSup (X.val a ⊓ Z.val c ⊓ ⨆ f : Y.carrier, Y.val f)
      (fun b ↦ Q.1 a b ⊓ (relDown R').1 b c), comp_apply]
  refine iSup_congr fun b ↦ ?_
  rw [relUp_apply, inf_top_comp_top_apply, relDown_apply]
  by_cases hb0 : Y.val b = ⊥
  · have hq0 : Q.1 a b = ⊥ := le_bot_iff.mp (by simpa [hb0] using Q.2 a b)
    simp [hq0, hb0]
  · by_cases hc0 : Z.val c = ⊥
    · have hr0 : R'.1 b c = ⊥ := le_bot_iff.mp (by simpa [hc0] using R'.2 b c)
      simp [hc0, hr0, arrowDown_of_le le_rfl]
    · rw [← hY b hb0, ← hZ c hc0, inf_right_comm (X.val a) (Z.val c) (Y.val b)]
      by_cases hdown : Y.val b ⊓ Z.val c ≤ R'.1 b c
      · rw [arrowDown_of_le hdown]
        have hqb : Q.1 a b ⊓ (Y.val b ⊓ Z.val c) = Q.1 a b ⊓ Z.val c := by
          rw [← inf_assoc, inf_eq_left.mpr (le_trans (Q.2 a b) inf_le_right)]
        rw [hqb]
        by_cases hq : Q.1 a b ⊓ Z.val c = ⊥
        · simp [hq]
        · rw [arrowUp_of_ne_bot hq, arrowUp_of_ne_bot hq, inf_assoc (X.val a),
            inf_assoc (X.val a), ← inf_assoc (Y.val b), inf_idem]
      · rw [arrowDown_of_not_le hdown, inf_bot_eq, arrowUp_bot, inf_bot_eq]""",

    # #6 (24L / 527T)
    "Papers.arxiv_2608_16777.HeytingAllegory.IsIdeal.comp_eq_inf": """ by
  refine le_antisymm (le_inf ?_ ?_) (le_of_eq ?_)
  · refine (comp_mono_right U le_top).trans_eq ?_
    conv_lhs => rw [← hU]
    rw [Category.assoc, Category.assoc, top_comp_top_left, hU]
  · refine (comp_mono_left le_top V).trans_eq ?_
    conv_lhs => rw [← hV]
    rw [← Category.assoc, top_comp_top_left, hV]
  · conv_lhs => rw [← hU, ← hV, ← Category.assoc (⊤ : A ⟶ A) U]
    rw [comp_top_inf_top_comp]
    conv_rhs => rw [← hU, ← hV]
    simp only [Category.assoc]
    conv_rhs => rw [← Category.assoc (⊤ : A ⟶ A) (⊤ : A ⟶ A) (V ≫ _), top_comp_top_left]""",

    # #7 (29L / 464T)
    "Papers.arxiv_2608_16777.isUniformAllegory_iff_up_comp_down": """ by
  refine ⟨fun hunif {A B C} Q R' ↦ ?_, fun hcomp ↦ ?_⟩
  · have h := IsHeytingAllegoryWithArrows.up_comp_down (hlu B) (hlu C) Q R'
    rwa [hunif A B C, hunif A C B, inf_top_eq, inf_top_eq] at h
  · refine ((HeytingAllegory.isUniformAllegory_tfae hunit).out 2 1).mp fun A B ↦ ?_
    have htop_ne : (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ A) ≠ ⊥ := fun h0 ↦ hne A B <| le_bot_iff.mp <| by
      refine (HeytingAllegory.le_comp_conv_comp (⊤ : A ⟶ B)).trans_eq ?_
      rw [HeytingAllegory.conv_top, ← Category.assoc, h0, HeytingAllegory.bot_comp]
    calc (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ A)
        = ArrowOperations.up (⊤ : A ⟶ B) ≫ ArrowOperations.down (⊤ : B ⟶ A) := by
            rw [IsHeytingAllegoryWithArrows.up_top (unit := unit),
              IsHeytingAllegoryWithArrows.down_top unit]
      _ = ArrowOperations.up ((⊤ : A ⟶ B) ≫ (⊤ : B ⟶ A)) := by
            rw [← hcomp, IsHeytingAllegoryWithArrows.down_top unit]
      _ = ⊤ := IsHeytingAllegoryWithArrows.up_eq_top_of_isIdeal hunit (hlu A) (hlu A)
            ((HeytingAllegory.isIdeal_top A B).comp (HeytingAllegory.isIdeal_top B A)) htop_ne""",

    # #8 (21L / 432T)
    "Papers.arxiv_2608_16777.HeytingAllegory.IsIdeal.himp": """ by
  refine isIdeal_of_le <| le_himp_iff.mpr ?_
  have h1 : (⊤ : A ⟶ A) ≫ ((X ⇨ Y) ⊓ X) ≫ (⊤ : B ⟶ B) ≤ Y :=
    (comp_mono_right _ (comp_mono_left (inf_comm (X ⇨ Y) X ▸ inf_himp_le) _)).trans_eq hY
  have h2 : (⊤ : A ⟶ A) ≫ ((X ⇨ Y) ⊓ X) ≫ (⊤ : B ⟶ B) =
      ((⊤ : A ⟶ A) ≫ (X ⇨ Y) ≫ (⊤ : B ⟶ B)) ⊓ X := by
    conv_lhs => rw [← hX, ← Category.assoc (⊤ : A ⟶ A) X]
    rw [inf_comp_top_comp, Category.assoc, comp_inf_top_comp, hX]
  rwa [h2] at h1""",

    # #9 (21L / 369T)
    "Papers.arxiv_2608_16777.HeytingAllegory.isUniformAllegory_tfae": """ by
  tfae_have 1 → 2 := fun h A B ↦ h A B A
  tfae_have 2 → 3 := fun h A ↦ h unit A
  tfae_have 3 → 1 := fun h A B C ↦ by
    rw [top_eq_top_unit_comp hunit A B, top_eq_top_unit_comp hunit B C, Category.assoc,
      ← Category.assoc (⊤ : unit ⟶ B), h B, top_comp_top_left, ← top_eq_top_unit_comp hunit A C]
  tfae_finish""",

    # #10 (24L / 323T)
    "Papers.arxiv_2608_16777.IsHeytingAllegoryWithArrows.up_down_comp": """ by
  have h := congrArg HeytingAllegory.conv
    (up_comp_down hB hA (HeytingAllegory.conv R') (HeytingAllegory.conv Q))
  have htop : (⊤ : C ⟶ A) ≫ (⊤ : A ⟶ B) =
      HeytingAllegory.conv ((⊤ : B ⟶ A) ≫ (⊤ : A ⟶ C)) := by
    rw [HeytingAllegory.conv_comp, HeytingAllegory.conv_top, HeytingAllegory.conv_top]
  rw [← ArrowOperations.conv_down Q, ← HeytingAllegory.conv_comp (ArrowOperations.down Q) R',
    ArrowOperations.up_conv, HeytingAllegory.conv_inf, HeytingAllegory.conv_conv,
    HeytingAllegory.conv_comp, HeytingAllegory.conv_top, HeytingAllegory.conv_top,
    htop, ← HeytingAllegory.conv_inf, ArrowOperations.up_conv, HeytingAllegory.conv_comp,
    HeytingAllegory.conv_conv, HeytingAllegory.conv_conv] at h
  exact h""",

    # #11 (14L / 271T)
    "Papers.arxiv_2608_16777.HeytingAllegory.IsIdeal.inf": """ by
  change (⊤ : A ⟶ A) ≫ (X ⊓ Y) ≫ (⊤ : B ⟶ B) = X ⊓ Y
  conv_lhs => rw [inf_comm, ← hX, ← Category.assoc (⊤ : A ⟶ A) X]
  rw [inf_comp_top_comp, Category.assoc, comp_inf_top_comp, hX, hY, inf_comm]""",

    # #12 (10L / 269T)
    "Papers.arxiv_2608_16777.HeytingAllegory.IsIdeal.comp": """ by
  change (⊤ : A ⟶ A) ≫ (X ≫ Z) ≫ (⊤ : C ⟶ C) = X ≫ Z
  rw [← hX, ← hZ]
  simp only [Category.assoc]
  rw [← Category.assoc (⊤ : A ⟶ A) (⊤ : A ⟶ A), top_comp_top_left, top_comp_top_left C C]""",

    # #13 (12L / 216T)
    "Papers.arxiv_2608_16777.RelObj.inf_top_comp_top_apply": """ by
  have h1 : ((⊤ : D ⟶ F) ≫ (⊤ : F ⟶ E)).1 d e =
      (D.val d ⊓ E.val e) ⊓ ⨆ f : F.carrier, F.val f := by
    rw [comp_apply, inf_iSup_eq]
    refine iSup_congr fun f ↦ ?_
    simp only [top_apply, inf_assoc]
    rw [← inf_assoc (F.val f), inf_idem, inf_comm (F.val f)]
  rw [inf_apply, h1, ← inf_assoc, inf_of_le_left (S.2 d e)]""",

    # #14 (19L / 201T)
    "Papers.arxiv_2608_16777.RelObj.HRelObj.isUniformObject": """ by
  rw [isUniformObject_relObj_iff]
  exact fun a _ ↦ le_antisymm (le_iSup (fun _ : X.carrier ↦ (⊤ : H)) a) (iSup_le fun _ ↦ le_rfl)""",

    # #15 (12L / 200T)
    "Papers.arxiv_2608_16777.HeytingAllegory.inf_comp_top_comp": """ by
  refine le_antisymm (le_inf (comp_mono_left inf_le_left S) ?_) ?_
  · refine (comp_mono_left inf_le_right S).trans ?_
    rw [Category.assoc]; exact comp_mono_right R' le_top
  · refine (dual_modular_law Q S _).trans ?_
    rw [Category.assoc]
    exact comp_mono_left (inf_le_inf_left Q (comp_mono_right R' le_top)) S""",

    # #16 (15L / 178T)
    "Papers.arxiv_2608_16777.ArrowOperations.conv_down": """ by
  have hle : ∀ {X Y : R} (S : X ⟶ Y),
      HeytingAllegory.conv (down S) ≤ down (HeytingAllegory.conv S) :=
    fun S ↦ (galois _ _).mp (by rw [up_conv]; exact HeytingAllegory.conv_mono (up_down_le S))
  exact le_antisymm (hle Q)
    (by simpa [HeytingAllegory.conv_conv] using HeytingAllegory.conv_mono (hle (HeytingAllegory.conv Q)))""",

    # #17 (15L / 163T)
    "Papers.arxiv_2608_16777.HeytingAllegory.Ideal.toUnit_himp": """ by
  let _ := heytingAlgebraIic (toUnit hunit (⊤ : Ideal A B))
  let e := isoRelativeUnit hunit A B
  have h1 : e (X ⇨ Y) = e X ⇨ e Y := le_antisymm
    (le_himp_iff.mpr <| by
      rw [← OrderIso.map_inf e, e.map_rel_iff]; exact inf_comm (X ⇨ Y) X ▸ inf_himp_le)
    (by
      have h2 : e.symm (e X ⇨ e Y) ≤ X ⇨ Y := le_himp_iff.mpr <| e.map_rel_iff.mp <| by
        rw [OrderIso.map_inf e, e.apply_symm_apply]; exact inf_comm (e X ⇨ e Y) (e X) ▸ inf_himp_le
      simpa using e.monotone h2)
  exact congrArg Subtype.val h1""",

    # #18 (9L / 154T)
    "Papers.arxiv_2608_16777.HeytingAllegory.Ideal.toUnit_top_eq_top": """ by
  ext
  change (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ unit) = ⊤
  rw [top_eq_top_unit_comp hunit A B, ← Category.assoc, ← Category.assoc, hA,
    Category.assoc, hB, top_comp_top_left]""",

    # #19 (16L / 151T)
    "Papers.arxiv_2608_16777.arrowUp_iSup": """ by
  by_cases h : (⨆ i, u i) = ⊥
  · rw [h, arrowUp_bot, eq_comm, iSup_eq_bot]
    exact fun i ↦ by rw [le_bot_iff.mp (show u i ≤ ⊥ from h ▸ le_iSup u i), arrowUp_bot]
  · rw [arrowUp_of_ne_bot h]
    have ⟨i₀, hi₀⟩ : ∃ i, u i ≠ ⊥ := by
      by_contra hall; push Not at hall; exact h (iSup_eq_bot.mpr hall)
    exact le_antisymm ((arrowUp_of_ne_bot (x := x) hi₀).symm.trans_le
      (le_iSup (fun i ↦ arrowUp x (u i)) i₀)) (iSup_le fun i ↦ arrowUp_le x (u i))""",

    # #20 (8L / 135T)
    "Papers.arxiv_2608_16777.HeytingAllegory.Ideal.fromUnit_toUnit": """ by
  ext
  change (⊤ : A ⟶ unit) ≫ ((⊤ : unit ⟶ A) ≫ X.1 ≫ (⊤ : B ⟶ unit)) ≫ (⊤ : unit ⟶ B) = X.1
  simp only [← Category.assoc, ← top_eq_top_unit_comp hunit A A]
  rw [Category.assoc, Category.assoc, ← top_eq_top_unit_comp hunit B B, X.2]""",
}
