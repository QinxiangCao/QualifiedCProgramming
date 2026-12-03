import AUXLib.Morphisms
import AUXLib.OrdersDecFact

/-! The Coq Structures.Orders interface closure used by BinaryTree.KEY_SIG.
This is not a migration of all of Structures.Orders. -/

namespace AUXLib.CoqOrders

universe u

abbrev comparison := Ordering
@[match_pattern] abbrev Eq : comparison := .eq
@[match_pattern] abbrev Lt : comparison := .lt
@[match_pattern] abbrev Gt : comparison := .gt

def CompOpp : comparison → comparison
  | .eq => .eq
  | .lt => .gt
  | .gt => .lt

inductive CompareSpec : Prop → Prop → Prop → comparison → Prop where
  | CompEq {Peq : Prop} (Plt Pgt : Prop) : Peq → CompareSpec Peq Plt Pgt .eq
  | CompLt (Peq : Prop) {Plt : Prop} (Pgt : Prop) : Plt → CompareSpec Peq Plt Pgt .lt
  | CompGt (Peq Plt : Prop) {Pgt : Prop} : Pgt → CompareSpec Peq Plt Pgt .gt

class StrictOrder {A : Type u} (R : A → A → Prop) : Prop where
  irrefl : ∀ x, ¬R x x
  trans : ∀ x y z, R x y → R y z → R x z

class PreOrder {A : Type u} (R : A → A → Prop) : Prop where
  refl : ∀ x, R x x
  trans : ∀ x y z, R x y → R y z → R x z

instance (priority := low) PreOrder_Reflexive {A : Type u} (R : A → A → Prop)
    [h : PreOrder R] : AUXLib.Reflexive R := ⟨h.refl⟩

instance (priority := low) PreOrder_Transitive {A : Type u} (R : A → A → Prop)
    [h : PreOrder R] : AUXLib.Transitive R := ⟨h.trans⟩

instance (priority := low) StrictOrder_Transitive {A : Type u} (R : A → A → Prop)
    [h : StrictOrder R] : AUXLib.Transitive R := ⟨h.trans⟩

class PartialOrder {A : Type u} (eq : A → A → Prop) [AUXLib.Equivalence eq]
    (le : A → A → Prop) [PreOrder le] : Prop where
  partial_order : ∀ x y, eq x y ↔ le x y ∧ le y x

class Antisymmetric (A : Type u) (eq : A → A → Prop) [AUXLib.Equivalence eq]
    (le : A → A → Prop) : Prop where
  antisym : ∀ {x y}, le x y → le y x → eq x y

structure OrderedTypeFull where
  t : Type u
  eq : t → t → Prop
  eq_equiv : AUXLib.Equivalence eq
  lt : t → t → Prop
  lt_strorder : StrictOrder lt
  lt_compat : Proper (eq ==> eq ==> Iff) lt
  compare : t → t → comparison
  compare_spec : ∀ x y, CompareSpec (eq x y) (lt x y) (lt y x) (compare x y)
  eq_dec : ∀ x y, Decidable (eq x y)
  le : t → t → Prop
  le_lteq : ∀ x y, le x y ↔ lt x y ∨ eq x y

namespace OrderedTypeFull

attribute [instance] eq_equiv lt_strorder lt_compat

def toDecidableSetoid (O : OrderedTypeFull.{u}) : DecidableSetoid O.t where
  eqv := O.eq
  refl := O.eq_equiv.refl
  symm := O.eq_equiv.symm _ _
  trans := O.eq_equiv.trans _ _ _
  decEqv := O.eq_dec

end OrderedTypeFull
end AUXLib.CoqOrders
