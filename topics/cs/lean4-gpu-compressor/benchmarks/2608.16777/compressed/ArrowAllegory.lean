module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Jowkar, Michael Winter, "Arrow
   Operations in Categories of Lattice-valued Relations", arXiv:2608.16777,
   https://arxiv.org/abs/2608.16777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16777.RelH

/-!
# Heyting Allegories with Arrows

Formalizes Section 4 of Jowkar and Winter (`arXiv:2608.16777`): the abstract axiomatization of
Heyting allegories with arrows, verification of the concrete models `Rel(H)`, `Rel^u(H)`, and
`H-Rel`, uniformity of the unit object, basic interior/closure and composition laws for arrow
operations, the abstract characterization of locally uniform Heyting allegories with arrows, and
the characterization of uniform Heyting allegories among non-degenerate locally uniform Heyting
allegories with arrows.

## Main declarations

- `IsHeytingAllegoryWithArrows`: axiomatization of a Heyting allegory with arrows relative to a
  unit object `unit`.
- `instIsHeytingAllegoryWithArrowsRelObj`, `instIsHeytingAllegoryWithArrowsRelUObj`,
  `hRelUnit`, `instIsHeytingAllegoryWithArrowsHRelObj`: `Rel(H)`, `Rel^u(H)`, and `H-Rel` are
  Heyting allegories with arrows.
- `IsHeytingAllegoryWithArrows.isUniformObject_unit`: the unit object is uniform.
- `IsHeytingAllegoryWithArrows.up_down`, `IsHeytingAllegoryWithArrows.down_up`,
  `IsHeytingAllegoryWithArrows.up_eq_self_iff_down_eq_self`,
  `IsHeytingAllegoryWithArrows.down_le`, `IsHeytingAllegoryWithArrows.down_down`,
  `IsHeytingAllegoryWithArrows.le_up`, `IsHeytingAllegoryWithArrows.up_up`,
  `IsHeytingAllegoryWithArrows.down_top`, `IsHeytingAllegoryWithArrows.down_id`,
  `IsHeytingAllegoryWithArrows.down_bot`, `IsHeytingAllegoryWithArrows.up_down_comp`,
  `IsHeytingAllegoryWithArrows.up_eq_top_of_isIdeal`: basic properties of Heyting allegories with
  arrows.
- `isLocallyUniform_and_arrows_iff`: abstract characterization of locally uniform Heyting
  allegories with arrows.
- `isUniformAllegory_iff_up_comp_down`: equivalence between uniformity and
  `up (Q ≫ down R') = up Q ≫ down R'` when all top relations are non-zero.

## Source correspondence

- `JowkarWinter.tex`, Section 4, `Def:Arrow` (lines 981–989): `IsHeytingAllegoryWithArrows`.
- `JowkarWinter.tex`, Section 4 (lines 1004–1014): `instIsHeytingAllegoryWithArrowsRelObj`,
  `instIsHeytingAllegoryWithArrowsRelUObj`, `hRelUnit`,
  `instIsHeytingAllegoryWithArrowsHRelObj`, `isUnit_relUUnit`, `isUnit_hRelUnit`,
  `isLocallyUniform_hRelObj`.
- `JowkarWinter.tex`, Section 4, `Lem:Unituniform` (lines 1018–1025):
  `IsHeytingAllegoryWithArrows.isUniformObject_unit`.
- `JowkarWinter.tex`, Section 4, `Lem:ArrowBasics` (lines 1029–1105):
  `IsHeytingAllegoryWithArrows.up_down`, `IsHeytingAllegoryWithArrows.down_up`,
  `IsHeytingAllegoryWithArrows.up_eq_self_iff_down_eq_self`,
  `IsHeytingAllegoryWithArrows.down_le`, `IsHeytingAllegoryWithArrows.down_down`,
  `IsHeytingAllegoryWithArrows.le_up`, `IsHeytingAllegoryWithArrows.up_up`,
  `IsHeytingAllegoryWithArrows.down_top`, `IsHeytingAllegoryWithArrows.down_id`,
  `IsHeytingAllegoryWithArrows.down_bot`, `IsHeytingAllegoryWithArrows.up_down_comp`,
  `IsHeytingAllegoryWithArrows.up_eq_top_of_isIdeal`.
- `JowkarWinter.tex`, Section 4, `Th:LUArrow` (lines 1109–1149):
  `isLocallyUniform_and_arrows_iff`.
- `JowkarWinter.tex`, Section 4, Theorem (lines 1155–1180): `isUniformAllegory_iff_up_comp_down`,
  `hRelObj_up_comp_down`.

## Formalization Notes

1. In `Def:Arrow` (2) (`JowkarWinter.tex`, line 985), `Lem:ArrowBasics` (5) (line 1037), and
   `Th:LUArrow` (2b) (line 1116), the display equations place `⊤_{AC} ≫ ⊤_{CB}` (respectively
   `⊤_{BA} ≫ ⊤_{AC}`) outside `up`, mirroring the misprint in `Th:RelHArrow` (2) (line 608).
   Notice that the paper's own proofs in Section 4 (`JowkarWinter.tex`, lines 1090, 1097, and 1141)
   apply the axiom with `⊤ ≫ ⊤` inside `up`, matching the valid identity `relUp_comp_down` in
   `Rel(H)`. See `Examples.lean` and `README.md#formalization-notes` for concrete counterexamples to
   the outer parenthesization in `Rel^u(H)`.
2. For `H-Rel` (`JowkarWinter.tex`, lines 668–670, 993–995, 1007–1014, and 1155–1161),
   `RelObj.HRelObj` makes `Nonempty carrier` explicit so that empty null objects are excluded and
   `H-Rel` is uniform (`isUniformAllegory_hRelObj`), while `RelObj.hRelObj_top_ne_bot` makes
   `[Nontrivial H]` explicit so that `⊤_{XY} ≠ ⊥_{XY}` holds. Note that `hRelObj_up_comp_down`
   holds for every complete Heyting algebra `H` (nontrivial or trivial).
-/

public section

namespace Papers.arxiv_2608_16777

open CategoryTheory
open scoped RelObj

universe v u w

/-! ### Definition of Heyting Allegories with Arrows and Concrete Models -/

/-- Repaired `Def:Arrow` (`JowkarWinter.tex`, lines 981–989): a Heyting allegory `R` with arrow
operations `(up, down)` and unit object `unit` is a Heyting allegory with arrows iff `up` preserves
identities and top relations, satisfies the uniform composition-downward law
`up (Q ≫ down R') ⊓ (⊤_{AB} ≫ ⊤_{BC}) = up (Q ⊓ (⊤_{AC} ≫ ⊤_{CB})) ≫ down R'` for uniform
objects `B, C`, and sends every non-zero endomorphism of `unit` to `⊤`.

Note that `⊤_{AC} ≫ ⊤_{CB}` sits inside `up` on the right-hand side so that `Rel(H)` and
`Rel^u(H)` are instances via `RelObj.relUp_comp_down` and so that the Section 4 proofs at lines
1090, 1097, and 1141 of `JowkarWinter.tex` apply verbatim (see `README.md#formalization-notes`). -/
class IsHeytingAllegoryWithArrows {R : Type u} [HeytingAllegory.{v} R]
    [ArrowOperations.{v, u} R] (unit : R) : Prop where
  /-- `Def:Arrow` (1a): `up (𝟙 A) = 𝟙 A` for every object `A`. -/
  up_id : ∀ A : R, ArrowOperations.up (𝟙 A) = 𝟙 A
  /-- `Def:Arrow` (1b): `up (⊤ : A ⟶ B) = ⊤` for all objects `A, B`. -/
  up_top : ∀ A B : R, ArrowOperations.up (⊤ : A ⟶ B) = ⊤
  /-- Repaired `Def:Arrow` (2): interaction of `up`, composition, and `down` on uniform `B, C`. -/
  up_comp_down : ∀ {A B C : R}, IsUniformObject unit B → IsUniformObject unit C →
    ∀ (Q : A ⟶ B) (R' : B ⟶ C),
      ArrowOperations.up (Q ≫ ArrowOperations.down R') ⊓ ((⊤ : A ⟶ B) ≫ (⊤ : B ⟶ C)) =
        ArrowOperations.up (Q ⊓ ((⊤ : A ⟶ C) ≫ (⊤ : C ⟶ B))) ≫ ArrowOperations.down R'
  /-- `Def:Arrow` (3): non-zero relations on `unit` satisfy `up Q = ⊤`. -/
  up_unit_eq_top : ∀ Q : unit ⟶ unit, Q ≠ ⊥ → ArrowOperations.up Q = ⊤

/-- `Rel(H)` is a Heyting allegory with arrows (`JowkarWinter.tex`, line 1004). -/
instance instIsHeytingAllegoryWithArrowsRelObj (H : Type w) [Order.Frame H] :
    IsHeytingAllegoryWithArrows (RelObj.relUnit.{u} H) where
  up_id := RelObj.relUp_id
  up_top := RelObj.relUp_top
  up_comp_down hB hC Q R' := RelObj.relUp_comp_down hB hC Q R'
  up_unit_eq_top := RelObj.relUp_unit_eq_top

/-- `relUUnit H` is a unit object in the full suballegory `Rel^u(H)`
(`JowkarWinter.tex`, line 1005). -/
theorem isUnit_relUUnit (H : Type w) [Order.Frame H] :
    HeytingAllegory.IsUnit (RelObj.relUUnit.{u} H) :=
  ⟨(RelObj.isUnit_relUnit.{u} H).1, fun X ↦ (RelObj.isUnit_relUnit.{u} H).2 X.1⟩

/-- `Rel^u(H)` is a Heyting allegory with arrows (`JowkarWinter.tex`, lines 1004–1006). -/
scoped instance instIsHeytingAllegoryWithArrowsRelUObj (H : Type w) [Order.Frame H] :
    IsHeytingAllegoryWithArrows (RelObj.relUUnit.{u} H) where
  up_id X := RelObj.relUp_id X.1
  up_top X Y := RelObj.relUp_top X.1 Y.1
  up_comp_down hB hC Q R' := RelObj.relUp_comp_down hB hC Q R'
  up_unit_eq_top := RelObj.relUp_unit_eq_top

/-- The canonical unit object `⟨PUnit, ⟨⟨⟩⟩⟩` of the full suballegory `H-Rel`
(`JowkarWinter.tex`, line 1005). -/
@[expose]
def hRelUnit (H : Type w) : RelObj.HRelObj.{u} H :=
  ⟨PUnit, ⟨⟨⟩⟩⟩

/-- `hRelUnit H` is a unit object in `H-Rel` (`JowkarWinter.tex`, line 1005). -/
theorem isUnit_hRelUnit (H : Type w) [Order.Frame H] :
    HeytingAllegory.IsUnit (hRelUnit.{u} H) :=
  ⟨(RelObj.isUnit_relUnit.{u} H).1, fun X ↦ (RelObj.isUnit_relUnit.{u} H).2 X.toRelObj⟩

/-- `H-Rel` is locally uniform (`JowkarWinter.tex`, lines 1005–1007). -/
theorem isLocallyUniform_hRelObj (H : Type w) [Order.Frame H] :
    IsLocallyUniform (RelObj.HRelObj.{u} H) (hRelUnit.{u} H) :=
  fun X ↦ X.isUniformObject

/-- `H-Rel` is a Heyting allegory with arrows (`JowkarWinter.tex`, lines 1004–1006). -/
instance instIsHeytingAllegoryWithArrowsHRelObj (H : Type w) [Order.Frame H] :
    IsHeytingAllegoryWithArrows (hRelUnit.{u} H) where
  up_id X := RelObj.relUp_id X.toRelObj
  up_top X Y := RelObj.relUp_top X.toRelObj Y.toRelObj
  up_comp_down hB hC Q R' := RelObj.relUp_comp_down hB hC Q R'
  up_unit_eq_top := RelObj.relUp_unit_eq_top

/-! ### Uniformity of the Unit and Basic Properties (`Lem:Unituniform`, `Lem:ArrowBasics`) -/

namespace IsHeytingAllegoryWithArrows

section Basics

variable {R : Type u} [HeytingAllegory.{v} R] [ArrowOperations.{v, u} R]

/-- `Lem:Unituniform`: in a Heyting allegory with arrows, the unit object `unit` is uniform
(`JowkarWinter.tex`, lines 1018–1025). -/
theorem isUniformObject_unit (unit : R) [IsHeytingAllegoryWithArrows unit] :
    IsUniformObject unit unit := by
  intro v hv
  rw [up_unit_eq_top (unit := unit) v hv]

/-- `Lem:ArrowBasics` (1a): `up (down Q) = down Q` (`JowkarWinter.tex`, line 1032). -/
theorem up_down (unit : R) [IsHeytingAllegoryWithArrows unit] {A B : R} (Q : A ⟶ B) :
    ArrowOperations.up (ArrowOperations.down Q) = ArrowOperations.down Q := by
  calc ArrowOperations.up (ArrowOperations.down Q)
      = ArrowOperations.up ((⊤ : A ⟶ B) ⊓ ArrowOperations.down Q) := by rw [top_inf_eq]
    _ = ArrowOperations.up (⊤ : A ⟶ B) ⊓ ArrowOperations.down Q :=
          ArrowOperations.up_inf_down (⊤ : A ⟶ B) Q
    _ = (⊤ : A ⟶ B) ⊓ ArrowOperations.down Q := by rw [up_top (unit := unit) A B]
    _ = ArrowOperations.down Q := top_inf_eq _

/-- `Lem:ArrowBasics` (1b): `down (up Q) = up Q` (`JowkarWinter.tex`, line 1032). -/
theorem down_up (unit : R) [IsHeytingAllegoryWithArrows unit] {A B : R} (Q : A ⟶ B) :
    ArrowOperations.down (ArrowOperations.up Q) = ArrowOperations.up Q := by
  calc ArrowOperations.down (ArrowOperations.up Q)
      = ArrowOperations.up (ArrowOperations.down (ArrowOperations.up Q)) :=
          (up_down unit (ArrowOperations.up Q)).symm
    _ = ArrowOperations.up Q := ArrowOperations.up_down_up Q

/-- `Lem:ArrowBasics` (2): `up Q = Q ↔ down Q = Q` (`JowkarWinter.tex`, line 1033). -/
theorem up_eq_self_iff_down_eq_self (unit : R) [IsHeytingAllegoryWithArrows unit]
    {A B : R} (Q : A ⟶ B) :
    ArrowOperations.up Q = Q ↔ ArrowOperations.down Q = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ArrowOperations.down Q
        = ArrowOperations.down (ArrowOperations.up Q) :=
            congrArg ArrowOperations.down h.symm
      _ = ArrowOperations.up Q := down_up unit Q
      _ = Q := h
  · calc ArrowOperations.up Q
        = ArrowOperations.up (ArrowOperations.down Q) :=
            congrArg ArrowOperations.up h.symm
      _ = ArrowOperations.down Q := up_down unit Q
      _ = Q := h

/-- `Lem:ArrowBasics` (3a): `down Q ≤ Q` (`JowkarWinter.tex`, line 1035). -/
theorem down_le (unit : R) [IsHeytingAllegoryWithArrows unit] {A B : R} (Q : A ⟶ B) :
    ArrowOperations.down Q ≤ Q :=
  up_down unit Q ▸ ArrowOperations.up_down_le Q

/-- `Lem:ArrowBasics` (3b): `down (down Q) = down Q` (`JowkarWinter.tex`, line 1035). -/
theorem down_down (unit : R) [IsHeytingAllegoryWithArrows unit] {A B : R} (Q : A ⟶ B) :
    ArrowOperations.down (ArrowOperations.down Q) = ArrowOperations.down Q := by
  calc ArrowOperations.down (ArrowOperations.down Q)
      = ArrowOperations.down (ArrowOperations.up (ArrowOperations.down Q)) :=
          congrArg ArrowOperations.down (up_down unit Q).symm
    _ = ArrowOperations.down Q := ArrowOperations.down_up_down Q

/-- `Lem:ArrowBasics` (3c): `Q ≤ up Q` (`JowkarWinter.tex`, line 1035). -/
theorem le_up (unit : R) [IsHeytingAllegoryWithArrows unit] {A B : R} (Q : A ⟶ B) :
    Q ≤ ArrowOperations.up Q :=
  down_up unit Q ▸ ArrowOperations.le_down_up Q

/-- `Lem:ArrowBasics` (3d): `up (up Q) = up Q` (`JowkarWinter.tex`, line 1035). -/
theorem up_up (unit : R) [IsHeytingAllegoryWithArrows unit] {A B : R} (Q : A ⟶ B) :
    ArrowOperations.up (ArrowOperations.up Q) = ArrowOperations.up Q := by
  calc ArrowOperations.up (ArrowOperations.up Q)
      = ArrowOperations.up (ArrowOperations.down (ArrowOperations.up Q)) :=
          congrArg ArrowOperations.up (down_up unit Q).symm
    _ = ArrowOperations.up Q := ArrowOperations.up_down_up Q

/-- `Lem:ArrowBasics` (4a): `down ⊤ = ⊤` (`JowkarWinter.tex`, line 1036). -/
theorem down_top (unit : R) [IsHeytingAllegoryWithArrows unit] (A B : R) :
    ArrowOperations.down (⊤ : A ⟶ B) = ⊤ :=
  (up_eq_self_iff_down_eq_self unit (⊤ : A ⟶ B)).mp (up_top (unit := unit) A B)

/-- `Lem:ArrowBasics` (4b): `down (𝟙 A) = 𝟙 A` (`JowkarWinter.tex`, line 1036). -/
theorem down_id (unit : R) [IsHeytingAllegoryWithArrows unit] (A : R) :
    ArrowOperations.down (𝟙 A) = 𝟙 A :=
  (up_eq_self_iff_down_eq_self unit (𝟙 A)).mp (up_id (unit := unit) A)

/-- `Lem:ArrowBasics` (4c): `down ⊥ = ⊥` (`JowkarWinter.tex`, line 1036). -/
theorem down_bot (unit : R) [IsHeytingAllegoryWithArrows unit] (A B : R) :
    ArrowOperations.down (⊥ : A ⟶ B) = ⊥ :=
  (up_eq_self_iff_down_eq_self unit (⊥ : A ⟶ B)).mp (ArrowOperations.up_bot A B)

/-- Repaired `Lem:ArrowBasics` (5): for uniform objects `A, B`,
`up (down Q ≫ R') ⊓ (⊤_{AB} ≫ ⊤_{BC}) = down Q ≫ up (R' ⊓ (⊤_{BA} ≫ ⊤_{AC}))`
(`JowkarWinter.tex`, lines 1037–1038 and 1065–1073). -/
theorem up_down_comp {unit : R} [IsHeytingAllegoryWithArrows unit]
    {A B C : R} (hA : IsUniformObject unit A) (hB : IsUniformObject unit B)
    (Q : A ⟶ B) (R' : B ⟶ C) :
    ArrowOperations.up (ArrowOperations.down Q ≫ R') ⊓ ((⊤ : A ⟶ B) ≫ (⊤ : B ⟶ C)) =
      ArrowOperations.down Q ≫
        ArrowOperations.up (R' ⊓ ((⊤ : B ⟶ A) ≫ (⊤ : A ⟶ C))) := by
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
  exact h

/-- `Lem:ArrowBasics` (6): if `A` and `B` are uniform objects and `Q : A ⟶ B` is a non-zero ideal,
then `up Q = ⊤` (`JowkarWinter.tex`, lines 1039–1040 and 1074–1103). -/
theorem up_eq_top_of_isIdeal {unit : R} (hunit : HeytingAllegory.IsUnit unit)
    [IsHeytingAllegoryWithArrows unit] {A B : R}
    (hA : IsUniformObject unit A) (hB : IsUniformObject unit B)
    {Q : A ⟶ B} (hQ : HeytingAllegory.IsIdeal Q) (hne : Q ≠ ⊥) :
    ArrowOperations.up Q = ⊤ := by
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
            ← HeytingAllegory.top_eq_top_unit_comp hunit A B]

end Basics

end IsHeytingAllegoryWithArrows

/-! ### Abstract Characterizations (`Th:LUArrow` and Uniformity Theorem) -/

/-- Repaired `Th:LUArrow` (`JowkarWinter.tex`, lines 1109–1149): a Heyting allegory `R` with unit
`unit` and arrow operations `(up, down)` is a locally uniform Heyting allegory with arrows iff:
(a) `up (𝟙 A) = 𝟙 A` for all `A`,
(b) `up (Q ≫ down R') ⊓ (⊤_{AB} ≫ ⊤_{BC}) = up (Q ⊓ (⊤_{AC} ≫ ⊤_{CB})) ≫ down R'` for all `Q, R'`,
and (c) `up Q = ⊤` for every non-zero ideal `Q`. -/
theorem isLocallyUniform_and_arrows_iff {R : Type u} [HeytingAllegory.{v} R]
    [ArrowOperations.{v, u} R] {unit : R} (hunit : HeytingAllegory.IsUnit unit) :
    (IsLocallyUniform R unit ∧ IsHeytingAllegoryWithArrows unit) ↔
      (∀ A : R, ArrowOperations.up (𝟙 A) = 𝟙 A) ∧
      (∀ {A B C : R} (Q : A ⟶ B) (R' : B ⟶ C),
        ArrowOperations.up (Q ≫ ArrowOperations.down R') ⊓ ((⊤ : A ⟶ B) ≫ (⊤ : B ⟶ C)) =
          ArrowOperations.up (Q ⊓ ((⊤ : A ⟶ C) ≫ (⊤ : C ⟶ B))) ≫ ArrowOperations.down R') ∧
      (∀ {A B : R} (Q : A ⟶ B),
        HeytingAllegory.IsIdeal Q → Q ≠ ⊥ → ArrowOperations.up Q = ⊤) := by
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
          rw [hc _ (HeytingAllegory.isIdeal_of_unit hunit _) hv_ne, top_inf_eq]

/-- Theorem (`JowkarWinter.tex`, lines 1155–1180): in a locally uniform Heyting allegory with
arrows satisfying `(⊤ : A ⟶ B) ≠ ⊥` for all objects `A, B`, uniformity of `R` is equivalent to the
unrestricted arrow-composition law `up (Q ≫ down R') = up Q ≫ down R'`. -/
theorem isUniformAllegory_iff_up_comp_down {R : Type u} [HeytingAllegory.{v} R]
    [ArrowOperations.{v, u} R] {unit : R} (hunit : HeytingAllegory.IsUnit unit)
    [IsHeytingAllegoryWithArrows unit] (hlu : IsLocallyUniform R unit)
    (hne : ∀ A B : R, (⊤ : A ⟶ B) ≠ ⊥) :
    HeytingAllegory.IsUniformAllegory R ↔
      ∀ {A B C : R} (Q : A ⟶ B) (R' : B ⟶ C),
        ArrowOperations.up (Q ≫ ArrowOperations.down R') =
          ArrowOperations.up Q ≫ ArrowOperations.down R' := by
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
            ((HeytingAllegory.isIdeal_top A B).comp (HeytingAllegory.isIdeal_top B A)) htop_ne

/-- Instantiation of `isUniformAllegory_iff_up_comp_down` on the standard arrow allegory `H-Rel`
for any complete Heyting algebra `H`: when `H` is nontrivial, all hypotheses (`IsUnit`,
`IsLocallyUniform`, `IsHeytingAllegoryWithArrows`, `(⊤ : A ⟶ B) ≠ ⊥`, and `IsUniformAllegory`)
hold simultaneously; when `H` is a subsingleton, all morphisms are equal, yielding the
unrestricted arrow-category composition law `up (Q ≫ down R') = up Q ≫ down R'`
(`JowkarWinter.tex`, lines 669–670, 998–1000, 1007–1014, and 1155–1161). -/
theorem hRelObj_up_comp_down {H : Type w} [Order.Frame H]
    {A B C : RelObj.HRelObj.{u} H} (Q : A ⟶ B) (R' : B ⟶ C) :
    ArrowOperations.up (Q ≫ ArrowOperations.down R') =
      ArrowOperations.up Q ≫ ArrowOperations.down R' := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact RelObj.hom_ext fun _ _ ↦ Subsingleton.elim _ _
  · exact (isUniformAllegory_iff_up_comp_down (isUnit_hRelUnit.{u} H)
      (isLocallyUniform_hRelObj.{u} H) RelObj.hRelObj_top_ne_bot).mp
      (RelObj.isUniformAllegory_hRelObj.{u} H) Q R'

end Papers.arxiv_2608_16777
