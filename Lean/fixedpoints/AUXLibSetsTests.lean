import AUXLib.ListSets
import AUXLib.SetsFastTac

namespace AUXLibSetsTests
open AUXLib Sets

-- Index, carrier, and auxiliary levels are independent except where general
-- union/intersection use the carrier itself as their auxiliary domain.
universe u v i j
example {T : Type u} [SETS.{u,i,j} T] [SETS_Properties T] {A : Type v}
    (f g : A → T) (xs : List A) (h : Forall (fun x => included (f x) (g x)) xs) :
    included (list_union (xs.map f)) (list_union (xs.map g)) := list_union_map_mono f g xs h
example {T : Type u} [SETS.{u,i,u} T] [SETS_Properties T] (xs : List T) :
    equiv (list_intersect xs) (general_intersect (listset xs)) := list_intersect_listset xs
example {T : Type u} [SETS.{u,i,j} T] (a b : T) :
    list_union [a,b] = union (union empty a) b := rfl
example {T : Type u} [SETS.{u,i,j} T] (a b : T) :
    list_intersect [a,b] = intersect (intersect full a) b := rfl
example {A : Type u} : AUXLib.Equivalence (@list_setequiv A) := inferInstance

private def privatePredicate (p : Prop) := p ∧ True
example {A : Type u} (x y : A) : singleton x y → x = y := by
  intro h
  guard_expr (sets_unfold_fast_term (singleton x y) : Prop) =ₛ singleton x y
  guard_expr (sets_unfold_fast_term_with_singleton (singleton x y) : Prop) =ₛ x = y
  sets_unfold in h
  guard_hyp h :ₛ x = y
  exact h

example (P Q : Prop) : True := by
  let q := P
  guard_expr (sets_unfold_fast_term q : Prop) =ₛ q
  guard_expr (sets_unfold_fast_term (let q' := P; q') : Prop) =ₛ P
  guard_expr (sets_unfold_fast_term (union P Q → Q) : Prop) =ₛ ((P ∨ Q) → Q)
  guard_expr (sets_unfold_fast_term (id P) : Prop) =ₛ id P
  trivial

example {A : Type u} (X Y : A → Prop) (a : A) :
    intersect X Y a → privatePredicate (X a) → intersect X Y a := by
  intro h hp
  sets_unfold at hp
  guard_hyp hp :ₛ privatePredicate (X a)
  sets_unfold in h
  guard_hyp h :ₛ X a ∧ Y a
  sets_unfold
  guard_target =ₛ X a ∧ Y a
  sets_unfold_fast
  exact h

example {A : Type u} (X : A → Prop) (x : A) (h : SetsEle.In x X) : X x := by
  sets_unfold_fast_in h
  guard_hyp h :ₛ X x
  exact h

example {A : Type u} (P Q : Prop) (a : A) :
    (SetProd.prod (T := A → Nat → Prop) (fun _ : A => P) (fun _ : Nat => Q)) a 0 ↔ P ∧ Q := by
  sets_unfold_fast
  guard_target =ₛ ((P ∧ Q) ↔ (P ∧ Q))
  rfl

section ProductNotation
open scoped SetProd
example {A : Type u} {B : Type v} (X : A → Prop) (Y : B → Prop) (a : A) (b : B) :
    (X × Y : A → B → Prop) a b ↔ X a ∧ Y b := Iff.rfl
example {A : Type u} {B : Type v} (a : A) (b : B) :
    (A × B : A → B → Prop) a b ↔ True ∧ True := Iff.rfl
end ProductNotation

example {A : Type u} (x : A) (s : Nat → A) :
    Rels.app (I := Nat → A) [x] s = NatFuncConn.natfunc_cons x s := by
  sets_unfold_fast
  guard_target =ₛ NatFuncConn.natfunc_cons x s = NatFuncConn.natfunc_cons x s
  rfl
example {A : Type u} (x : A) (s : Streams.Stream A) :
    Rels.app (I := Streams.Stream A) [x] s = Streams.Cons x s := by
  sets_unfold_fast
  guard_target =ₛ Streams.Cons x s = Streams.Cons x s
  rfl

#print axioms list_union_listset
#print axioms list_intersect_listset
end AUXLibSetsTests
