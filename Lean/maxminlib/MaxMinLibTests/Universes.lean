import AUXLib.SetoidRewrite
import MaxMinLib.Interface

open AUXLib MaxMinLib
open scoped MaxMinLib.MaxMinNotation

universe u v

namespace MaxMinLibTests

section Construction
variable {T : Type u} (le : T -> T -> Prop)
variable (hr : forall x, le x x)
variable (ht : forall x y z, le x y -> le y z -> le x z)
variable (ha : forall x y, le x y -> le y x -> x = y)
variable (hd : forall x y, Sumbool (le x y) (le y x))

example : TotalOrder le := Build_TotalOrder T le hr ht ha hd

example : (Build_TotalOrder T le hr ht ha hd).le_total = hd := rfl

example (o : TotalOrder le) :
    (match o with | Build_TotalOrder _ _ _ _ _ total => total) = o.le_total := by
  cases o
  rfl

example (o : TotalOrder le) :
    Build_TotalOrder T le o.le_refl o.le_trans o.le_antisym o.le_total = o := by
  cases o
  rfl

example (x y : T) (h : le x y) :
    @le_max T le (Build_TotalOrder T le hr ht ha hd) x y = y := by
  letI : TotalOrder le := Build_TotalOrder T le hr ht ha hd
  exact max_r le x y h

end Construction

section Relations
-- No TotalOrder instance: these interfaces work for arbitrary relations in Coq.
variable {T : Type u} {A : Type v} (le : T -> T -> Prop)
variable (P Q : A -> Prop) (f : A -> T) (a : A) (n default : T)

example : max_object_of_subset le P f a =
    (P a /\ forall b, P b -> le (f b) (f a)) := rfl
example : max_value_of_subset le P f n =
    (exists a, max_object_of_subset le P f a /\ f a = n) := rfl
example : max_value_of_subset_with_default le P f default n =
    ((max_value_of_subset le P f n /\ le default n) \/
      ((forall a, P a -> le (f a) default) /\ default = n)) := rfl

example : min_object_of_subset le P f a =
    (P a /\ forall b, P b -> le (f a) (f b)) := rfl
example : min_value_of_subset le P f n =
    (exists a, min_object_of_subset le P f a /\ f a = n) := rfl
example : min_value_of_subset_with_default le P f default n =
    ((min_value_of_subset le P f n /\ le n default) \/
      ((forall a, P a -> le default (f a)) /\ n = default)) := rfl

example (h : max_object_of_subset le P f a) : P a := max_object_legal le f P a h
example (h : min_object_of_subset le P f a) : P a := min_object_legal le f P a h

example : max_value_of_subset_with_default le (Sets.empty : A -> Prop) f default default :=
  max_default_default le f Sets.empty default (fun _ h => h)
example : min_value_of_subset_with_default le (Sets.empty : A -> Prop) f default default :=
  min_default_default le f Sets.empty default (fun _ h => h)

example : (n is-the-max-of f x in-which x satisfies P x) =
    max_value_of_subset le P f n := rfl
example : (n is-the-max-of f x in-which x satisfies P x with-default default) =
    max_value_of_subset_with_default le P f default n := rfl
example : (the-max-of f x in-which x satisfies P x) = max_value_of_subset le P f := rfl
example : (n is-the-min-of f x in-which x satisfies P x) =
    min_value_of_subset le P f n := rfl
example : (n is-the-min-of f x in-which x satisfies P x with-default default) =
    min_value_of_subset_with_default le P f default n := rfl
example : (the-min-of f x in-which x satisfies P x) = min_value_of_subset le P f := rfl

example : Proper (Sets.equiv ==> Eq ==> Eq ==> Iff) (max_object_of_subset (A := A) le) := inferInstance

example (h : Sets.equiv P Q) (hp : max_object_of_subset le P f a) :
    max_object_of_subset le Q f a := by
  rel_rw [← h]
  exact hp

example (h : Sets.equiv P Q) (hp : max_object_of_subset le P f a) :
    max_object_of_subset le Q f a := by
  rel_rw [h] at hp
  exact hp

example : Proper (Sets.equiv ==> Eq ==> Eq ==> Iff) (max_value_of_subset (A := A) le) := inferInstance

example (h : Sets.equiv P Q) (hp : max_value_of_subset le P f n) :
    max_value_of_subset le Q f n := by
  rel_rw [← h]
  exact hp

example (h : Sets.equiv P Q) (hp : max_value_of_subset le P f n) :
    max_value_of_subset le Q f n := by
  rel_rw [h] at hp
  exact hp

example : Proper (Sets.equiv ==> Eq ==> Eq ==> Eq ==> Iff) (max_value_of_subset_with_default (A := A) le) := inferInstance

example (h : Sets.equiv P Q) (hp : max_value_of_subset_with_default le P f default n) :
    max_value_of_subset_with_default le Q f default n := by
  rel_rw [← h]
  exact hp

example (h : Sets.equiv P Q) (hp : max_value_of_subset_with_default le P f default n) :
    max_value_of_subset_with_default le Q f default n := by
  rel_rw [h] at hp
  exact hp

example : Proper (Sets.equiv ==> Eq ==> Eq ==> Iff) (min_object_of_subset (A := A) le) := inferInstance

example (h : Sets.equiv P Q) (hp : min_object_of_subset le P f a) :
    min_object_of_subset le Q f a := by
  rel_rw [← h]
  exact hp

example (h : Sets.equiv P Q) (hp : min_object_of_subset le P f a) :
    min_object_of_subset le Q f a := by
  rel_rw [h] at hp
  exact hp

example : Proper (Sets.equiv ==> Eq ==> Eq ==> Iff) (min_value_of_subset (A := A) le) := inferInstance

example (h : Sets.equiv P Q) (hp : min_value_of_subset le P f n) :
    min_value_of_subset le Q f n := by
  rel_rw [← h]
  exact hp

example (h : Sets.equiv P Q) (hp : min_value_of_subset le P f n) :
    min_value_of_subset le Q f n := by
  rel_rw [h] at hp
  exact hp

example : Proper (Sets.equiv ==> Eq ==> Eq ==> Eq ==> Iff) (min_value_of_subset_with_default (A := A) le) := inferInstance

example (h : Sets.equiv P Q) (hp : min_value_of_subset_with_default le P f default n) :
    min_value_of_subset_with_default le Q f default n := by
  rel_rw [← h]
  exact hp

example (h : Sets.equiv P Q) (hp : min_value_of_subset_with_default le P f default n) :
    min_value_of_subset_with_default le Q f default n := by
  rel_rw [h] at hp
  exact hp

end Relations

section ConcreteLevels

private def liftedLe (x y : ULift.{u} Nat) : Prop := x.down <= y.down

private def liftedOrder : TotalOrder liftedLe.{u} :=
  Build_TotalOrder _ liftedLe
    (fun x => Nat.le_refl x.down)
    (fun _ _ _ => Nat.le_trans)
    (fun x y hxy hyx => by cases x; cases y; congr; exact Nat.le_antisymm hxy hyx)
    (fun x y => if h : x.down <= y.down then .left h else
      .right (by change y.down <= x.down; omega))

example : @le_max _ liftedLe liftedOrder (ULift.up 3 : ULift.{2} Nat) (ULift.up 5) =
    ULift.up 5 := rfl
example : @le_max _ liftedLe liftedOrder (ULift.up 7 : ULift.{2} Nat) (ULift.up 2) =
    ULift.up 7 := rfl
example : @le_min _ liftedLe liftedOrder (ULift.up 3 : ULift.{2} Nat) (ULift.up 5) =
    ULift.up 3 := rfl
example : @le_min _ liftedLe liftedOrder (ULift.up 7 : ULift.{2} Nat) (ULift.up 2) =
    ULift.up 2 := rfl

example : max_value_of_subset liftedLe
    (Sets.singleton (ULift.up 4 : ULift.{1} Nat))
    (fun a => (ULift.up a.down : ULift.{2} Nat)) (ULift.up 4) := by
  letI := liftedOrder.{2}
  exact (max_singleton liftedLe (ULift.up 4)
    (fun a : ULift.{1} Nat => (ULift.up a.down : ULift.{2} Nat)) (ULift.up 4)).mpr rfl

example : min_value_of_subset liftedLe
    (Sets.singleton (ULift.up 4 : ULift.{2} Nat))
    (fun a => (ULift.up a.down : ULift.{1} Nat)) (ULift.up 4) := by
  letI := liftedOrder.{1}
  exact (min_singleton liftedLe (ULift.up 4)
    (fun a : ULift.{2} Nat => (ULift.up a.down : ULift.{1} Nat)) (ULift.up 4)).mpr rfl

example (P : ULift.{2} Nat -> Prop) (h : exists a, P a) :
    exists n, min_value_of_subset Nat.le P (fun a => a.down) n :=
  min_nonempty_exists (fun a => a.down) P h

example (P Q : ULift.{2} Nat -> Prop) :
    Sets.equiv (min_value_of_subset Nat.le (Sets.union P Q) (fun a => a.down))
      (min_value_of_subset Nat.le
        (Sets.union (min_value_of_subset Nat.le P (fun a => a.down))
          (min_value_of_subset Nat.le Q (fun a => a.down))) id) :=
  min_union_iff (fun a => a.down) P Q

example (a : ULift.{2} Nat) :
    exists m, min_object_of_subset Z_op_le (Sets.singleton a)
      (fun b => some (b.down : Int)) m := by
  apply Z_op_finite_min (fun b => some (b.down : Int)) (Sets.singleton a) [a] a
  · exact List.mem_cons_self
  · exact rfl
  · intro y hy
    change a = y at hy
    subst y
    exact List.mem_cons_self

end ConcreteLevels

#print axioms MaxMinLib.Build_TotalOrder
#print axioms MaxMinLib.max_unique
#print axioms MaxMinLib.max_object_of_subset_congr
#print axioms MaxMinLib.min_value_of_subset_with_default_congr
#print axioms MaxMinLib.min_nonempty_exists

end MaxMinLibTests
