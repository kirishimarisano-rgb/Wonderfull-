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

public import Papers.arxiv_2608_16777.Ideals

/-!
# The Heyting Allegory of Lattice-Valued Relations `Rel(H)`

Formalizes Section 3 (excluding the matrix counterexamples, which are in `Examples.lean`) of
Jowkar and Winter (`arXiv:2608.16777`): the category `Rel(H)` of `H`-valued subsets and bounded
`H`-valued relations, its Heyting allegory and unit structure, arrow operations `(up, down)` in
abstract Heyting allegories and in `Rel(H)`, uniform objects, the main arrow properties of
`Rel(H)`, and the full suballegories `Rel^u(H)` and `H-Rel`.

## Main declarations

- `RelObj`, `RelHom`, `instHeytingAllegoryRelObj`, `relUnit`, `isUnit_relUnit`: `Rel(H)` as a
  Heyting allegory with unit `(PUnit, ⊤)`.
- `ArrowOperations`: pair of arrow operations `(up, down)` on a Heyting allegory.
- `relUp`, `relDown`, `instArrowOperationsRelObj`: arrow operations on `Rel(H)`.
- `IsUniformObject`, `IsLocallyUniform`, `isUniformObject_relObj_iff`: uniform objects and their
  characterization in `Rel(H)`.
- `relUp_id`, `relUp_top`, `relUp_comp_down`, `relUp_unit_eq_top`: arrow properties in `Rel(H)`.
- `RelUObj`, `HRelObj`, `HRelObj.toRelUObj`, `isUniformAllegory_hRelObj`: the full suballegories
  `Rel^u(H)` and `H-Rel` (`H-Rel ↪ Rel^u(H) ↪ Rel(H)`), and uniformity of `H-Rel`.

## Source correspondence

- `JowkarWinter.tex`, Section 3 (lines 398–435): `RelObj`, `RelHom`.
- `JowkarWinter.tex`, Section 3, `Th:RelHHeyting`: `instHeytingAllegoryRelObj`, `isUnit_relUnit`.
- `JowkarWinter.tex`, Section 3, `Def:RelHOperators`: `relUp`, `relDown`.
- `JowkarWinter.tex`, Section 3, `Def:PairArrows` & `Lem:PairArrowsBasics`: `ArrowOperations`
  and `ArrowOperations.*`.
- `JowkarWinter.tex`, Section 3, `Th:RelHArrowPair`: `instArrowOperationsRelObj`.
- `JowkarWinter.tex`, Section 3, Definition (lines 555–560) & `Lem:RelHobjectuniform`:
  `IsUniformObject`, `IsLocallyUniform`, `isUniformObject_relObj_iff`.
- `JowkarWinter.tex`, Section 3, `Th:RelHArrow`: `relUp_id`, `relUp_top`, `relUp_comp_down`,
  `relUp_unit_eq_top`.
- `JowkarWinter.tex`, Section 3 (lines 667–670) & Section 4 (lines 1007–1014): `RelUObj`,
  `HRelObj`, `HRelObj.toRelUObj`, `isUniformAllegory_hRelObj`, `hRelObj_top_ne_bot`.

## Formalization Notes

1. In `Lem:RelHobjectuniform` (`JowkarWinter.tex`, lines 565–567), the paper states that `(A, α)`
   is uniform iff `α = const (⨆ a, α a)`. When `α a = ⊥` for some `a` while `⨆ a', α a' ≠ ⊥`,
   the indicator relation `v_a` in line 578 is `⊥`, so uniformity does not apply to `v_a`. The
   exact equivalence `isUniformObject_relObj_iff` is `∀ a, α a ≠ ⊥ → α a = ⨆ a', α a'`.
2. In `Th:RelHArrow` (2) (`JowkarWinter.tex`, line 608), the right-hand side is printed as
   `(up Q ⊓ (⊤_{AC} ≫ ⊤_{CB})) ≫ down R`, applying `Lem:ArrowComponents` (3) without
   `Q(a, b) ≤ sup γ`. The valid identity in `Rel(H)` for uniform `B, C` is
   `up (Q ≫ down R) ⊓ (⊤_{AB} ≫ ⊤_{BC}) = up (Q ⊓ (⊤_{AC} ≫ ⊤_{CB})) ≫ down R`
   (`relUp_comp_down`). See `Examples.lean` and `README.md#formalization-notes` for counterexamples.
3. For the full suballegory `H-Rel` (`JowkarWinter.tex`, lines 668–670, 993–995, 1007–1014, and
   1155–1161), `HRelObj` makes `nonempty : Nonempty carrier` explicit (matching Winter (2007)
   `L-Rel`, which excludes empty null objects so that `⨆ b, (⊤ : H) = ⊤` in
   `isUniformAllegory_hRelObj`), and `hRelObj_top_ne_bot` makes `[Nontrivial H]` explicit so that
   `⊤_{XY} ≠ ⊥_{XY}` holds.
-/

public section

namespace Papers.arxiv_2608_16777

open CategoryTheory

universe v u w

/-! ### Abstract Pair of Arrow Operations -/

/-- A pair `(up, down)` of arrow operations on a Heyting allegory `R`
(`JowkarWinter.tex`, `Def:PairArrows`). -/
class ArrowOperations (R : Type u) [HeytingAllegory.{v} R] : Type max u (v + 1) where
  /-- Upward arrow operation `Q^{↑}`. -/
  up : ∀ {A B : R}, (A ⟶ B) → (A ⟶ B)
  /-- Downward arrow operation `Q^{↓}`. -/
  down : ∀ {A B : R}, (A ⟶ B) → (A ⟶ B)
  /-- Galois correspondence `up Q ≤ S ↔ Q ≤ down S`. -/
  galois : ∀ {A B : R} (Q S : A ⟶ B), up Q ≤ S ↔ Q ≤ down S
  /-- Distributivity of `up` over `· ⊓ down S`. -/
  up_inf_down : ∀ {A B : R} (Q S : A ⟶ B), up (Q ⊓ down S) = up Q ⊓ down S
  /-- Commutation of `up` with converse. -/
  up_conv : ∀ {A B : R} (Q : A ⟶ B),
    up (HeytingAllegory.conv Q) = HeytingAllegory.conv (up Q)

namespace ArrowOperations

section PairBasics

variable {R : Type u} [HeytingAllegory.{v} R] [ArrowOperations.{v, u} R]

/-- The Galois connection `GaloisConnection up down` on each hom-set. -/
lemma galoisConnection (A B : R) :
    GaloisConnection (up : (A ⟶ B) → (A ⟶ B)) (down : (A ⟶ B) → (A ⟶ B)) :=
  fun Q S ↦ galois Q S

/-- `Lem:PairArrowsBasics` (1a): `Q ≤ down (up Q)`. -/
lemma le_down_up {A B : R} (Q : A ⟶ B) : Q ≤ down (up Q) :=
  (galoisConnection A B).le_u_l Q

/-- `Lem:PairArrowsBasics` (1b): `up (down Q) ≤ Q`. -/
lemma up_down_le {A B : R} (Q : A ⟶ B) : up (down Q) ≤ Q :=
  (galoisConnection A B).l_u_le Q

/-- `Lem:PairArrowsBasics` (2a): `down` is monotone. -/
lemma down_mono {A B : R} : Monotone (down : (A ⟶ B) → (A ⟶ B)) :=
  (galoisConnection A B).monotone_u

/-- `Lem:PairArrowsBasics` (2b): `up` is monotone. -/
lemma up_mono {A B : R} : Monotone (up : (A ⟶ B) → (A ⟶ B)) :=
  (galoisConnection A B).monotone_l

/-- `Lem:PairArrowsBasics` (3a): `up (down (up Q)) = up Q`. -/
@[simp]
lemma up_down_up {A B : R} (Q : A ⟶ B) : up (down (up Q)) = up Q :=
  (galoisConnection A B).l_u_l_eq_l Q

/-- `Lem:PairArrowsBasics` (3b): `down (up (down Q)) = down Q`. -/
@[simp]
lemma down_up_down {A B : R} (Q : A ⟶ B) : down (up (down Q)) = down Q :=
  (galoisConnection A B).u_l_u_eq_u Q

/-- `Lem:PairArrowsBasics` (4a): `down (Q ⊓ S) = down Q ⊓ down S`. -/
@[simp]
lemma down_inf {A B : R} (Q S : A ⟶ B) : down (Q ⊓ S) = down Q ⊓ down S :=
  (galoisConnection A B).u_inf

/-- `Lem:PairArrowsBasics` (4b): `up (Q ⊔ S) = up Q ⊔ up S`. -/
@[simp]
lemma up_sup {A B : R} (Q S : A ⟶ B) : up (Q ⊔ S) = up Q ⊔ up S :=
  (galoisConnection A B).l_sup

/-- `Lem:PairArrowsBasics` (5): `up ⊥ = ⊥`. -/
@[simp]
lemma up_bot (A B : R) : up (⊥ : A ⟶ B) = ⊥ :=
  (galoisConnection A B).l_bot

/-- `Lem:PairArrowsBasics` (6): `conv (down Q) = down (conv Q)`. -/
@[simp]
lemma conv_down {A B : R} (Q : A ⟶ B) :
    HeytingAllegory.conv (down Q) = down (HeytingAllegory.conv Q) := by
  have hle : ∀ {X Y : R} (S : X ⟶ Y),
      HeytingAllegory.conv (down S) ≤ down (HeytingAllegory.conv S) :=
    fun S ↦ (galois _ _).mp (by rw [up_conv]; exact HeytingAllegory.conv_mono (up_down_le S))
  exact le_antisymm (hle Q)
    (by simpa [HeytingAllegory.conv_conv] using HeytingAllegory.conv_mono (hle
      (HeytingAllegory.conv Q)))

end PairBasics

end ArrowOperations

section UniformObjects

variable {R : Type u} [HeytingAllegory.{v} R] [ArrowOperations.{v, u} R]

/-- An object `A` of a Heyting allegory with unit `unit` and arrow operations is uniform iff
`up v ≫ ⊤_{A, unit} = ⊤_{unit, A} ≫ ⊤_{A, unit}` for every non-zero `v : unit ⟶ A`
(`JowkarWinter.tex`, Definition at lines 555–560). -/
@[expose]
def IsUniformObject (unit A : R) : Prop :=
  ∀ v : unit ⟶ A, v ≠ ⊥ →
    ArrowOperations.up v ≫ (⊤ : A ⟶ unit) = (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)

/-- A Heyting allegory with unit `unit` and arrow operations is locally uniform iff all of its
objects are uniform (`JowkarWinter.tex`, line 559). -/
@[expose]
def IsLocallyUniform (R : Type u) [HeytingAllegory.{v} R] [ArrowOperations.{v, u} R]
    (unit : R) : Prop :=
  ∀ A : R, IsUniformObject unit A

end UniformObjects

/-! ### The Category `Rel(H)` of `H`-Valued Relations -/

/-- An object `(A, α)` of `Rel(H)` consists of a carrier type `A` and an `H`-valued subset
`α : A → H` (`JowkarWinter.tex`, line 400). -/
structure RelObj (H : Type w) : Type (max (u + 1) w) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Membership degree map into `H`. -/
  val : carrier → H

/-- A morphism `Q : (A, α) ⟶ (B, β)` in `Rel(H)` is an `H`-valued relation `Q : A → B → H`
bounded componentwise by `α(a) ⊓ β(b)` (`JowkarWinter.tex`, line 403). -/
abbrev RelHom {H : Type w} [Order.Frame H] (X Y : RelObj.{u} H) : Type (max u w) :=
  { Q : X.carrier → Y.carrier → H // ∀ a b, Q a b ≤ X.val a ⊓ Y.val b }

namespace RelObj

section Operations

variable {H : Type w} [Order.Frame H]

/-- Identity relation on `(A, α)`: diagonal entries `α(a)` and `⊥` off-diagonal
(`JowkarWinter.tex`, line 417). -/
@[expose]
noncomputable def relId (X : RelObj.{u} H) : RelHom X X :=
  ⟨fun a a' ↦ by classical exact if a = a' then X.val a else ⊥, by
    intro a a'
    dsimp only
    classical
    split_ifs with h
    · subst h; simp
    · simp⟩

/-- Composition `(Q ; R)(a, c) := ⨆ b, Q(a, b) ⊓ R(b, c)` in `Rel(H)`
(`JowkarWinter.tex`, line 405). -/
@[expose]
noncomputable def relComp {X Y Z : RelObj.{u} H}
    (Q : RelHom X Y) (R' : RelHom Y Z) : RelHom X Z :=
  ⟨fun a c ↦ ⨆ b : Y.carrier, Q.1 a b ⊓ R'.1 b c, by
    intro a c
    refine iSup_le fun b ↦ ?_
    exact le_inf
      (le_trans inf_le_left (le_trans (Q.2 a b) inf_le_left))
      (le_trans inf_le_right (le_trans (R'.2 b c) inf_le_right))⟩

/-- Converse `Q^⌣(b, a) := Q(a, b)` in `Rel(H)` (`JowkarWinter.tex`, line 419). -/
@[expose]
def relConv {X Y : RelObj.{u} H} (Q : RelHom X Y) : RelHom Y X :=
  ⟨fun b a ↦ Q.1 a b, fun b a ↦ inf_comm (X.val a) (Y.val b) ▸ Q.2 a b⟩

/-- Left residual `(S / R)(a, b) := (⨅ c, R(b, c) →_{α(a) ⊓ β(b)} S(a, c)) ⊓ (α(a) ⊓ β(b))` in
`Rel(H)` (`JowkarWinter.tex`, line 430; intersecting with `α(a) ⊓ β(b)` ensures membership in
`↓(α(a) ⊓ β(b))` even when `C` is empty). -/
@[expose]
noncomputable def relLres {X Y Z : RelObj.{u} H}
    (S : RelHom X Z) (R' : RelHom Y Z) : RelHom X Y :=
  ⟨fun a b ↦ (⨅ c : Z.carrier, relHimp (X.val a ⊓ Y.val b) (R'.1 b c) (S.1 a c)) ⊓
      (X.val a ⊓ Y.val b),
   fun _ _ ↦ inf_le_right⟩

/-- Componentwise Heyting algebra structure on `RelHom X Y` (`JowkarWinter.tex`, lines 421–427). -/
scoped instance instHeytingAlgebraRelHom (X Y : RelObj.{u} H) :
    HeytingAlgebra (RelHom X Y) where
  sup Q R' := ⟨fun a b ↦ Q.1 a b ⊔ R'.1 a b, fun a b ↦ sup_le (Q.2 a b) (R'.2 a b)⟩
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 a b := sup_le (h1 a b) (h2 a b)
  inf Q R' := ⟨fun a b ↦ Q.1 a b ⊓ R'.1 a b,
    fun a b ↦ le_trans inf_le_left (Q.2 a b)⟩
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 a b := le_inf (h1 a b) (h2 a b)
  top := ⟨fun a b ↦ X.val a ⊓ Y.val b, fun _ _ ↦ le_rfl⟩
  le_top Q a b := Q.2 a b
  bot := ⟨fun _ _ ↦ ⊥, fun _ _ ↦ bot_le⟩
  bot_le _ _ _ := bot_le
  himp Q R' := ⟨fun a b ↦ relHimp (X.val a ⊓ Y.val b) (Q.1 a b) (R'.1 a b),
    fun _ _ ↦ inf_le_right⟩
  le_himp_iff U Q R' := by
    refine ⟨fun h a b ↦ (le_relHimp_iff (U.2 a b)).mp (h a b),
            fun h a b ↦ (le_relHimp_iff (U.2 a b)).mpr (h a b)⟩
  compl Q := ⟨fun a b ↦ relHimp (X.val a ⊓ Y.val b) (Q.1 a b) ⊥,
    fun _ _ ↦ inf_le_right⟩
  himp_bot _ := rfl

/-- Category structure on `RelObj.{u} H`. -/
noncomputable instance instCategoryRelObj : Category.{max u w} (RelObj.{u} H) where
  Hom X Y := RelHom X Y
  id X := relId X
  comp Q R' := relComp Q R'
  id_comp {X Y} Q := by
    ext a b
    dsimp [relComp, relId]
    classical
    refine le_antisymm (iSup_le fun a' ↦ ?_) ?_
    · split_ifs with h
      · subst h; exact inf_le_right
      · simp
    · calc Q.1 a b = (if a = a then X.val a else ⊥) ⊓ Q.1 a b := by
            simp [inf_of_le_right (le_trans (Q.2 a b) inf_le_left)]
        _ ≤ ⨆ a' : X.carrier, (if a = a' then X.val a else ⊥) ⊓ Q.1 a' b :=
            le_iSup (fun a' : X.carrier ↦ (if a = a' then X.val a else ⊥) ⊓ Q.1 a' b) a
  comp_id {X Y} Q := by
    ext a b
    dsimp [relComp, relId]
    classical
    refine le_antisymm (iSup_le fun b' ↦ ?_) ?_
    · split_ifs with h
      · subst h; exact inf_le_left
      · simp
    · calc Q.1 a b = Q.1 a b ⊓ (if b = b then Y.val b else ⊥) := by
            simp [inf_of_le_left (le_trans (Q.2 a b) inf_le_right)]
        _ ≤ ⨆ b' : Y.carrier, Q.1 a b' ⊓ (if b' = b then Y.val b' else ⊥) :=
            le_iSup (fun b' : Y.carrier ↦ Q.1 a b' ⊓ (if b' = b then Y.val b' else ⊥)) b
  assoc {W X Y Z} P Q R' := by
    ext a d
    dsimp [relComp]
    simp_rw [iSup_inf_eq, inf_iSup_eq, inf_assoc]
    exact iSup_comm

/-- Extensionality for morphisms in `Rel(H)`. -/
@[ext]
lemma hom_ext {X Y : RelObj.{u} H} {Q R' : X ⟶ Y} (h : ∀ a b, Q.1 a b = R'.1 a b) :
    Q = R' :=
  Subtype.ext (funext fun a ↦ funext fun b ↦ h a b)

/-- `Th:RelHHeyting` (part 1): `Rel(H)` is a Heyting allegory. -/
noncomputable instance instHeytingAllegoryRelObj :
    HeytingAllegory.{max u w} (RelObj.{u} H) where
  toCategory := instCategoryRelObj
  homHeytingAlgebra X Y := instHeytingAlgebraRelHom X Y
  conv Q := relConv Q
  conv_mono h b a := h a b
  conv_comp Q R' := by
    refine Subtype.ext (funext fun c ↦ funext fun a ↦ ?_)
    dsimp [relConv, CategoryStruct.comp, relComp]
    exact iSup_congr fun b ↦ inf_comm _ _
  conv_conv _ := rfl
  modular_law {X Y Z} Q R' S := by
    intro a c
    change (⨆ b : Y.carrier, Q.1 a b ⊓ R'.1 b c) ⊓ S.1 a c ≤
      ⨆ b : Y.carrier, Q.1 a b ⊓ (R'.1 b c ⊓ ⨆ a' : X.carrier, Q.1 a' b ⊓ S.1 a' c)
    rw [iSup_inf_eq]
    refine iSup_le fun b ↦ ?_
    have hb : (Q.1 a b ⊓ R'.1 b c) ⊓ S.1 a c ≤
        Q.1 a b ⊓ (R'.1 b c ⊓ ⨆ a' : X.carrier, Q.1 a' b ⊓ S.1 a' c) := by
      refine le_inf (le_trans inf_le_left inf_le_left)
        (le_inf (le_trans inf_le_left inf_le_right) ?_)
      calc (Q.1 a b ⊓ R'.1 b c) ⊓ S.1 a c
          ≤ Q.1 a b ⊓ S.1 a c := inf_le_inf_right _ inf_le_left
        _ ≤ ⨆ a' : X.carrier, Q.1 a' b ⊓ S.1 a' c :=
            le_iSup (fun a' : X.carrier ↦ Q.1 a' b ⊓ S.1 a' c) a
    exact le_trans hb (le_iSup (fun b' : Y.carrier ↦
      Q.1 a b' ⊓ (R'.1 b' c ⊓ ⨆ a' : X.carrier, Q.1 a' b' ⊓ S.1 a' c)) b)
  lres S R' := relLres S R'
  comp_le_iff_le_lres {X Y Z} U R' S := by
    dsimp [CategoryStruct.comp, relComp, relLres]
    refine ⟨fun h a b ↦ le_inf (le_iInf fun c ↦ ?_) (U.2 a b),
            fun h a c ↦ iSup_le fun b ↦ ?_⟩
    · rw [le_relHimp_iff (U.2 a b)]
      exact le_trans (le_iSup (fun b' : Y.carrier ↦ U.1 a b' ⊓ R'.1 b' c) b) (h a c)
    · have hbc : U.1 a b ≤ relHimp (X.val a ⊓ Y.val b) (R'.1 b c) (S.1 a c) :=
        le_trans (le_trans (h a b) inf_le_left) (iInf_le _ c)
      rwa [le_relHimp_iff (U.2 a b)] at hbc

@[simp]
lemma comp_apply {X Y Z : RelObj.{u} H} (Q : X ⟶ Y) (R' : Y ⟶ Z)
    (a : X.carrier) (c : Z.carrier) :
    (Q ≫ R').1 a c = ⨆ b : Y.carrier, Q.1 a b ⊓ R'.1 b c :=
  rfl

@[simp]
lemma conv_apply {X Y : RelObj.{u} H} (Q : X ⟶ Y) (b : Y.carrier) (a : X.carrier) :
    (HeytingAllegory.conv Q).1 b a = Q.1 a b :=
  rfl

@[simp]
lemma top_apply {X Y : RelObj.{u} H} (a : X.carrier) (b : Y.carrier) :
    (⊤ : X ⟶ Y).1 a b = X.val a ⊓ Y.val b :=
  rfl

@[simp]
lemma bot_apply {X Y : RelObj.{u} H} (a : X.carrier) (b : Y.carrier) :
    (⊥ : X ⟶ Y).1 a b = ⊥ :=
  rfl

@[simp]
lemma inf_apply {X Y : RelObj.{u} H} (Q R' : X ⟶ Y) (a : X.carrier) (b : Y.carrier) :
    (Q ⊓ R').1 a b = Q.1 a b ⊓ R'.1 a b :=
  rfl

@[simp]
lemma sup_apply {X Y : RelObj.{u} H} (Q R' : X ⟶ Y) (a : X.carrier) (b : Y.carrier) :
    (Q ⊔ R').1 a b = Q.1 a b ⊔ R'.1 a b :=
  rfl

end Operations

section Unit

/-- The canonical unit object `(PUnit, fun _ ↦ ⊤)` of `Rel(H)` (`JowkarWinter.tex`, line 437). -/
abbrev relUnit (H : Type w) [Order.Frame H] : RelObj.{u} H :=
  ⟨PUnit, fun _ ↦ ⊤⟩

/-- `Th:RelHHeyting` (part 2): `(PUnit, fun _ ↦ ⊤)` is a unit in `Rel(H)`. -/
theorem isUnit_relUnit (H : Type w) [Order.Frame H] :
    HeytingAllegory.IsUnit (relUnit.{u} H) := by
  refine ⟨?_, ?_⟩
  · ext ⟨⟩ ⟨⟩
    dsimp [CategoryStruct.id, relId]
    classical
    simp
  · intro X a a'
    dsimp [CategoryStruct.id, relId, HeytingAllegory.conv, relConv]
    classical
    split_ifs with h
    · subst h
      calc X.val a = (X.val a ⊓ ⊤) ⊓ (X.val a ⊓ ⊤) := by simp
        _ ≤ ⨆ b : PUnit, (X.val a ⊓ ⊤) ⊓ (X.val a ⊓ ⊤) :=
            le_iSup (fun _ : PUnit ↦ (X.val a ⊓ ⊤) ⊓ (X.val a ⊓ ⊤)) ⟨⟩
    · exact bot_le

end Unit

section ArrowOps

variable {H : Type w} [Order.Frame H]

/-! ### Arrow Operations and Uniform Objects in `Rel(H)` -/

/-- Upward arrow operation `Q^{↑}` on `Rel(H)` (`JowkarWinter.tex`, `Def:RelHOperators`). -/
@[expose]
noncomputable def relUp {X Y : RelObj.{u} H} (Q : X ⟶ Y) : X ⟶ Y :=
  ⟨fun a b ↦ arrowUp (X.val a ⊓ Y.val b) (Q.1 a b), fun _ _ ↦ arrowUp_le _ _⟩

/-- Downward arrow operation `Q^{↓}` on `Rel(H)` (`JowkarWinter.tex`, `Def:RelHOperators`). -/
@[expose]
noncomputable def relDown {X Y : RelObj.{u} H} (Q : X ⟶ Y) : X ⟶ Y :=
  ⟨fun a b ↦ arrowDown (X.val a ⊓ Y.val b) (Q.1 a b), fun _ _ ↦ arrowDown_le _ _⟩

@[simp]
lemma relUp_apply {X Y : RelObj.{u} H} (Q : X ⟶ Y) (a : X.carrier) (b : Y.carrier) :
    (relUp Q).1 a b = arrowUp (X.val a ⊓ Y.val b) (Q.1 a b) :=
  rfl

@[simp]
lemma relDown_apply {X Y : RelObj.{u} H} (Q : X ⟶ Y) (a : X.carrier) (b : Y.carrier) :
    (relDown Q).1 a b = arrowDown (X.val a ⊓ Y.val b) (Q.1 a b) :=
  rfl

/-- `Th:RelHArrowPair`: `(relUp, relDown)` is a pair of arrow operations on `Rel(H)`. -/
noncomputable instance instArrowOperationsRelObj :
    ArrowOperations.{max u w, max (u + 1) w} (RelObj.{u} H) where
  up Q := relUp Q
  down Q := relDown Q
  galois {X Y} Q R' := by
    refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
    · by_cases hq : Q.1 a b = ⊥
      · simp [hq]
      · have hup : (relUp Q).1 a b = X.val a ⊓ Y.val b := arrowUp_of_ne_bot hq
        have hle : X.val a ⊓ Y.val b ≤ R'.1 a b := hup ▸ h a b
        rw [relDown_apply, arrowDown_of_le hle]
        exact Q.2 a b
    · by_cases hr : X.val a ⊓ Y.val b ≤ R'.1 a b
      · rw [relUp_apply]
        exact le_trans (arrowUp_le _ _) hr
      · have hdown : (relDown R').1 a b = ⊥ := arrowDown_of_not_le hr
        have hq0 : Q.1 a b = ⊥ := le_bot_iff.mp (hdown ▸ h a b)
        simp [hq0]
  up_inf_down {X Y} Q R' := by
    ext a b
    dsimp [relUp, relDown]
    by_cases hq : Q.1 a b = ⊥
    · simp [hq]
    · by_cases hr : X.val a ⊓ Y.val b ≤ R'.1 a b
      · rw [arrowDown_of_le hr, arrowUp_of_ne_bot hq, inf_idem]
        have hqinf : Q.1 a b ⊓ (X.val a ⊓ Y.val b) ≠ ⊥ := by
          rwa [inf_of_le_left (Q.2 a b)]
        rw [arrowUp_of_ne_bot hqinf]
      · rw [arrowDown_of_not_le hr, inf_bot_eq, arrowUp_bot, inf_bot_eq]
  up_conv {X Y} Q := by
    ext b a
    dsimp [relUp, HeytingAllegory.conv, relConv]
    rw [inf_comm (Y.val b) (X.val a)]

@[simp]
lemma up_eq_relUp {X Y : RelObj.{u} H} (Q : X ⟶ Y) :
    ArrowOperations.up Q = relUp Q :=
  rfl

@[simp]
lemma down_eq_relDown {X Y : RelObj.{u} H} (Q : X ⟶ Y) :
    ArrowOperations.down Q = relDown Q :=
  rfl

/-- Evaluation of `⊤_{unit, X} ≫ ⊤_{X, unit}` at `((), ())` is `⨆ a, X.val a`
(`JowkarWinter.tex`, lines 571–576). -/
lemma top_unit_comp_top_apply (X : RelObj.{u} H) :
    ((⊤ : relUnit.{u} H ⟶ X) ≫ (⊤ : X ⟶ relUnit.{u} H)).1 ⟨⟩ ⟨⟩ =
      ⨆ a : X.carrier, X.val a := by
  rw [comp_apply]
  exact iSup_congr fun a : X.carrier ↦ by simp [relUnit]

/-- Repaired `Lem:RelHobjectuniform`: an object `(A, α)` in `Rel(H)` is uniform iff
`α(a) = ⨆ a', α(a')` whenever `α(a) ≠ ⊥` (see `README.md#formalization-notes` for why `α(a) = ⊥` is
excluded). -/
theorem isUniformObject_relObj_iff (X : RelObj.{u} H) :
    IsUniformObject (relUnit.{u} H) X ↔
      ∀ a : X.carrier, X.val a ≠ ⊥ → X.val a = ⨆ a' : X.carrier, X.val a' := by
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
      rw [arrowUp_of_ne_bot ha₀, inf_idem]

/-- When every value `α(a)` is non-zero, uniformity of `(A, α)` in `Rel(H)` coincides with
`α = const (⨆ a, α a)` (`JowkarWinter.tex`, `Lem:RelHobjectuniform`). -/
theorem isUniformObject_relObj_iff_of_ne_bot {X : RelObj.{u} H}
    (hne : ∀ a : X.carrier, X.val a ≠ ⊥) :
    IsUniformObject (relUnit.{u} H) X ↔ X.val = fun _ ↦ ⨆ a : X.carrier, X.val a := by
  rw [isUniformObject_relObj_iff]
  exact ⟨fun h ↦ funext fun a ↦ h a (hne a), fun h a _ ↦ congrFun h a⟩

/-- Helper formula for intersecting a morphism `S : D ⟶ E` with `⊤_{DF} ≫ ⊤_{FE}` in `Rel(H)`
(`JowkarWinter.tex`, lines 632–637). -/
lemma inf_top_comp_top_apply {D E F : RelObj.{u} H} (S : D ⟶ E)
    (d : D.carrier) (e : E.carrier) :
    (S ⊓ ((⊤ : D ⟶ F) ≫ (⊤ : F ⟶ E))).1 d e =
      S.1 d e ⊓ ⨆ f : F.carrier, F.val f := by
  have h1 : ((⊤ : D ⟶ F) ≫ (⊤ : F ⟶ E)).1 d e =
      (D.val d ⊓ E.val e) ⊓ ⨆ f : F.carrier, F.val f := by
    rw [comp_apply, inf_iSup_eq]
    refine iSup_congr fun f ↦ ?_
    simp only [top_apply, inf_assoc]
    rw [← inf_assoc (F.val f), inf_idem, inf_comm (F.val f)]
  rw [inf_apply, h1, ← inf_assoc, inf_of_le_left (S.2 d e)]

/-- `Th:RelHArrow` (1): `up (𝟙 X) = 𝟙 X` and `up (⊤ : X ⟶ Y) = ⊤` in `Rel(H)`. -/
theorem relUp_id (X : RelObj.{u} H) : relUp (𝟙 X) = 𝟙 X := by
  ext a₁ a₂
  dsimp [relUp, CategoryStruct.id, relId]
  classical
  split_ifs with h
  · subst h
    by_cases ha : X.val a₁ = ⊥
    · simp [ha]
    · simp [arrowUp_of_ne_bot ha]
  · simp

/-- `Th:RelHArrow` (1b): `up (⊤ : X ⟶ Y) = ⊤` in `Rel(H)`. -/
theorem relUp_top (X Y : RelObj.{u} H) : relUp (⊤ : X ⟶ Y) = ⊤ := by
  ext a b
  by_cases h : X.val a ⊓ Y.val b = ⊥
  · simp [h]
  · simp [arrowUp_of_ne_bot h]

/-- Repaired `Th:RelHArrow` (2): for uniform objects `Y, Z` in `Rel(H)`,
`up (Q ≫ down R) ⊓ (⊤_{XY} ≫ ⊤_{YZ}) = up (Q ⊓ (⊤_{XZ} ≫ ⊤_{ZY})) ≫ down R`
(see `README.md#formalization-notes` for why `⊤_{XZ} ≫ ⊤_{ZY}` must be inside `up`). -/
theorem relUp_comp_down {X Y Z : RelObj.{u} H}
    (hY : IsUniformObject (relUnit.{u} H) Y) (hZ : IsUniformObject (relUnit.{u} H) Z)
    (Q : X ⟶ Y) (R' : Y ⟶ Z) :
    relUp (Q ≫ relDown R') ⊓ ((⊤ : X ⟶ Y) ≫ (⊤ : Y ⟶ Z)) =
      relUp (Q ⊓ ((⊤ : X ⟶ Z) ≫ (⊤ : Z ⟶ Y))) ≫ relDown R' := by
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
      · rw [arrowDown_of_not_le hdown, inf_bot_eq, arrowUp_bot, inf_bot_eq]

/-- `Th:RelHArrow` (3): if `Q : relUnit H ⟶ relUnit H` is non-zero, then `up Q = ⊤`. -/
theorem relUp_unit_eq_top (Q : relUnit.{u} H ⟶ relUnit.{u} H) (hQ : Q ≠ ⊥) :
    relUp Q = ⊤ := by
  ext ⟨⟩ ⟨⟩
  have hne : Q.1 ⟨⟩ ⟨⟩ ≠ ⊥ := by
    intro h0
    apply hQ
    ext ⟨⟩ ⟨⟩
    exact h0
  simp [arrowUp_of_ne_bot hne]

end ArrowOps

/-! ### Full Suballegories `Rel^u(H)` and `H-Rel` -/

section Suballegories

/-- An object of the full suballegory `Rel^u(H)` of uniform objects in `Rel(H)`
(`JowkarWinter.tex`, line 667). -/
abbrev RelUObj (H : Type w) [Order.Frame H] : Type (max (u + 1) w) :=
  { X : RelObj.{u} H // IsUniformObject (relUnit.{u} H) X }

/-- The canonical unit object of `Rel^u(H)`. -/
@[expose]
def relUUnit (H : Type w) [Order.Frame H] : RelUObj.{u} H :=
  ⟨relUnit.{u} H, fun v hv ↦ by rw [up_eq_relUp, relUp_unit_eq_top v hv]⟩

/-- An object of the full suballegory `H-Rel` of non-empty objects `(A, fun _ ↦ ⊤)` in `Rel(H)`,
coinciding with the standard arrow allegory `L-Rel` of Winter (2007) where empty null objects are
excluded (`JowkarWinter.tex`, lines 668–670, 993–995, and 1007–1014). -/
structure HRelObj (H : Type w) : Type (u + 1) where
  /-- Underlying non-empty carrier type. -/
  carrier : Type u
  /-- Non-emptiness of the carrier, excluding null objects in `H-Rel`. -/
  nonempty : Nonempty carrier

/-- Embedding of `HRelObj H` into `RelObj H` via the constant `⊤` valuation. -/
@[expose]
def HRelObj.toRelObj {H : Type w} [Order.Frame H] (X : HRelObj.{u} H) : RelObj.{u} H :=
  ⟨X.carrier, fun _ ↦ ⊤⟩

/-- Every object of `H-Rel` is uniform in `Rel(H)`. -/
theorem HRelObj.isUniformObject {H : Type w} [Order.Frame H] (X : HRelObj.{u} H) :
    IsUniformObject (relUnit.{u} H) X.toRelObj := by
  rw [isUniformObject_relObj_iff]
  exact fun a _ ↦ le_antisymm (le_iSup (fun _ : X.carrier ↦ (⊤ : H)) a) (iSup_le fun _ ↦ le_rfl)

/-- Full-suballegory inclusion `H-Rel ↪ Rel^u(H)` (`JowkarWinter.tex`, lines 67–68 & 668–669). -/
@[expose]
def HRelObj.toRelUObj {H : Type w} [Order.Frame H] (X : HRelObj.{u} H) : RelUObj.{u} H :=
  ⟨X.toRelObj, X.isUniformObject⟩

section SuballegoryInstances

variable {H : Type w} [Order.Frame H]

/-- Category structure on `RelUObj.{u} H` as a full subcategory of `RelObj.{u} H`. -/
noncomputable scoped instance instCategoryRelUObj : Category.{max u w} (RelUObj.{u} H) where
  Hom X Y := RelHom X.1 Y.1
  id X := relId X.1
  comp Q R' := relComp Q R'
  id_comp Q := instCategoryRelObj.id_comp Q
  comp_id Q := instCategoryRelObj.comp_id Q
  assoc P Q R' := instCategoryRelObj.assoc P Q R'

/-- Heyting allegory structure on `RelUObj.{u} H`. -/
noncomputable scoped instance instHeytingAllegoryRelUObj :
    HeytingAllegory.{max u w} (RelUObj.{u} H) where
  toCategory := instCategoryRelUObj
  homHeytingAlgebra X Y := instHeytingAlgebraRelHom X.1 Y.1
  conv Q := relConv Q
  conv_mono h := instHeytingAllegoryRelObj.conv_mono h
  conv_comp Q R' := instHeytingAllegoryRelObj.conv_comp Q R'
  conv_conv Q := instHeytingAllegoryRelObj.conv_conv Q
  modular_law Q R' S := instHeytingAllegoryRelObj.modular_law Q R' S
  lres S R' := relLres S R'
  comp_le_iff_le_lres X R' S := instHeytingAllegoryRelObj.comp_le_iff_le_lres X R' S

/-- Arrow operations on `RelUObj.{u} H`. -/
noncomputable scoped instance instArrowOperationsRelUObj :
    ArrowOperations.{max u w, max (u + 1) w} (RelUObj.{u} H) where
  up Q := relUp Q
  down Q := relDown Q
  galois Q R' := instArrowOperationsRelObj.galois Q R'
  up_inf_down Q R' := instArrowOperationsRelObj.up_inf_down Q R'
  up_conv Q := instArrowOperationsRelObj.up_conv Q

end SuballegoryInstances

/-- `Rel^u(H)` is locally uniform (`JowkarWinter.tex`, line 1006). -/
theorem isLocallyUniform_relUObj (H : Type w) [Order.Frame H] :
    IsLocallyUniform (RelUObj.{u} H) (relUUnit.{u} H) := by
  intro X v hv
  exact X.2 v hv

section HRelInstances

variable {H : Type w} [Order.Frame H]

/-- Category structure on `HRelObj.{u} H` as a full subcategory of `RelObj.{u} H`. -/
noncomputable instance instCategoryHRelObj : Category.{max u w} (HRelObj.{u} H) where
  Hom X Y := RelHom X.toRelObj Y.toRelObj
  id X := relId X.toRelObj
  comp Q R' := relComp Q R'
  id_comp Q := instCategoryRelObj.id_comp Q
  comp_id Q := instCategoryRelObj.comp_id Q
  assoc P Q R' := instCategoryRelObj.assoc P Q R'

/-- Heyting allegory structure on `HRelObj.{u} H`. -/
noncomputable instance instHeytingAllegoryHRelObj :
    HeytingAllegory.{max u w} (HRelObj.{u} H) where
  toCategory := instCategoryHRelObj
  homHeytingAlgebra X Y := instHeytingAlgebraRelHom X.toRelObj Y.toRelObj
  conv Q := relConv Q
  conv_mono h := instHeytingAllegoryRelObj.conv_mono h
  conv_comp Q R' := instHeytingAllegoryRelObj.conv_comp Q R'
  conv_conv Q := instHeytingAllegoryRelObj.conv_conv Q
  modular_law Q R' S := instHeytingAllegoryRelObj.modular_law Q R' S
  lres S R' := relLres S R'
  comp_le_iff_le_lres U R' S := instHeytingAllegoryRelObj.comp_le_iff_le_lres U R' S

/-- Arrow operations on `HRelObj.{u} H`. -/
noncomputable instance instArrowOperationsHRelObj :
    ArrowOperations.{max u w, u + 1} (HRelObj.{u} H) where
  up Q := relUp Q
  down Q := relDown Q
  galois Q R' := instArrowOperationsRelObj.galois Q R'
  up_inf_down Q R' := instArrowOperationsRelObj.up_inf_down Q R'
  up_conv Q := instArrowOperationsRelObj.up_conv Q

end HRelInstances

/-- In `H-Rel`, `⊤_{XY} ≫ ⊤_{YZ} = ⊤_{XZ}` for all objects `X, Y, Z`
(`JowkarWinter.tex`, lines 1007–1014). -/
theorem hRelObj_top_comp_top {H : Type w} [Order.Frame H]
    (X Y Z : HRelObj.{u} H) :
    (⊤ : X ⟶ Y) ≫ (⊤ : Y ⟶ Z) = (⊤ : X ⟶ Z) := by
  refine Subtype.ext (funext fun a ↦ funext fun c ↦ ?_)
  dsimp [CategoryStruct.comp, relComp, Top.top, instHeytingAlgebraRelHom, HRelObj.toRelObj]
  simp only [top_inf_eq]
  refine le_antisymm (iSup_le fun _ ↦ le_rfl) ?_
  rcases Y.nonempty with ⟨b₀⟩
  exact le_iSup (fun _ : Y.carrier ↦ (⊤ : H)) b₀

/-- `H-Rel` is a uniform Heyting allegory (`JowkarWinter.tex`, lines 1007–1014). -/
theorem isUniformAllegory_hRelObj (H : Type w) [Order.Frame H] :
    HeytingAllegory.IsUniformAllegory (HRelObj.{u} H) :=
  fun X Y Z ↦ hRelObj_top_comp_top X Y Z

/-- Over a nontrivial complete Heyting algebra `H`, `H-Rel` has no null hom-sets:
`(⊤ : X ⟶ Y) ≠ ⊥` for all objects `X, Y` (`JowkarWinter.tex`, lines 993–995 & 1155–1156). -/
theorem hRelObj_top_ne_bot {H : Type w} [Order.Frame H] [Nontrivial H]
    (X Y : HRelObj.{u} H) : (⊤ : X ⟶ Y) ≠ ⊥ := by
  rcases X.nonempty with ⟨a⟩
  rcases Y.nonempty with ⟨b⟩
  intro h
  have hab : (⊤ : X ⟶ Y).1 a b = (⊥ : X ⟶ Y).1 a b :=
    congrFun (congrFun (congrArg Subtype.val h) a) b
  dsimp [Top.top, Bot.bot, instHeytingAlgebraRelHom, HRelObj.toRelObj] at hab
  rw [top_inf_eq] at hab
  exact top_ne_bot hab

end Suballegories

end RelObj

end Papers.arxiv_2608_16777
