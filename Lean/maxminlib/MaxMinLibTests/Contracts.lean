import Lean
import MaxMinLib.Interface

open Lean Meta Elab Command Term
open AUXLib MaxMinLib

universe u v

-- These signatures intentionally retain named binders even when unused in their result.
set_option linter.unusedVariables false

namespace MaxMinLibTests

private partial def checkBinderKinds (actual expected : Expr) : MetaM Unit := do
  match actual.consumeMData, expected.consumeMData with
  | .forallE n a b bi, .forallE _ c d di
  | .lam n a b bi, .lam _ c d di =>
      unless bi == di do throwError "binder kind mismatch at {n}: {reprStr bi} versus {reprStr di}"
      checkBinderKinds a c
      withLocalDecl n bi a fun x => checkBinderKinds (b.instantiate1 x) (d.instantiate1 x)
  | .app f a, .app g b =>
      checkBinderKinds f g
      checkBinderKinds a b
  | .letE n a b c _, .letE _ d e f _ =>
      checkBinderKinds a d
      checkBinderKinds b e
      withLetDecl n a b fun x => checkBinderKinds (c.instantiate1 x) (f.instantiate1 x)
  | _, _ => pure ()

private def checkAllowedAxioms (name : Name)
    (allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]) : CoreM Unit := do
  for axiomName in ← collectAxioms name do
    unless allowed.contains axiomName do
      throwError "unexpected axiom: {axiomName}"

-- Check elaboration/binder modes and also submit an ordinary example to the kernel.
elab "check_maxmin_api " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let actual <- elabTerm (← `(@$decl)) none
    let ty <- elabType expected
    let actualTy <- inferType actual
    unless ← isDefEq actualTy ty do
      throwError "API type mismatch for {decl}"
    checkBinderKinds (← instantiateMVars actualTy) (← instantiateMVars ty)
    checkAllowedAxioms actual.getAppFn.constName!
  elabCommand (← `(example : $expected := @$decl))

private def narrowCarrier {T : Type} (_le : T -> T -> Prop) : Type := T
private def sharedCarriers {T A : Type u} (_f : A -> T) : Type u := A
private def explicitCarrier (T : Type u) : Type u := T

/-- error: API type mismatch for narrowCarrier -/
#guard_msgs in
check_maxmin_api narrowCarrier : forall {T : Type u}, (T -> T -> Prop) -> Type u

/-- error: API type mismatch for sharedCarriers -/
#guard_msgs in
check_maxmin_api sharedCarriers : forall {T : Type u} {A : Type v}, (A -> T) -> Type v

/-- error: binder kind mismatch at T: Lean.BinderInfo.default versus Lean.BinderInfo.implicit -/
#guard_msgs in
check_maxmin_api explicitCarrier : forall {T : Type u}, Type u

private def implicitCallback (f : forall {x : Nat}, x = x) : True := by trivial
private def deepCallback (f : (forall {x : Nat}, x = x) -> True) : True := by trivial
private def instanceCallback (f : forall [inst : Inhabited Nat], True) : True := by trivial

/-- error: binder kind mismatch at x: Lean.BinderInfo.implicit versus Lean.BinderInfo.default -/
#guard_msgs in
check_maxmin_api implicitCallback : (forall (x : Nat), x = x) -> True

/-- error: binder kind mismatch at x: Lean.BinderInfo.implicit versus Lean.BinderInfo.default -/
#guard_msgs in
check_maxmin_api deepCallback : ((forall (x : Nat), x = x) -> True) -> True

/-- error: binder kind mismatch at inst: Lean.BinderInfo.instImplicit versus Lean.BinderInfo.default -/
#guard_msgs in
check_maxmin_api instanceCallback : (Inhabited Nat -> True) -> True

/-- error: unexpected axiom: propext -/
#guard_msgs in
run_elab checkAllowedAxioms ``propext #[]

check_maxmin_api MaxMinLib.TotalOrder :
  forall {T : Type u}, (T -> T -> Prop) -> Type u

check_maxmin_api MaxMinLib.Build_TotalOrder :
  forall (T : Type u) (le : T -> T -> Prop),
    (forall x, le x x) ->
    (forall x y z, le x y -> le y z -> le x z) ->
    (forall x y, le x y -> le y x -> x = y) ->
    (forall x y, AUXLib.Sumbool (le x y) (le y x)) -> TotalOrder le

check_maxmin_api MaxMinLib.TotalOrder.le_refl :
  forall {T : Type u} {le : T -> T -> Prop} [TotalOrder le] (x : T), le x x
check_maxmin_api MaxMinLib.TotalOrder.le_trans :
  forall {T : Type u} {le : T -> T -> Prop} [TotalOrder le] (x y z : T),
    le x y -> le y z -> le x z
check_maxmin_api MaxMinLib.TotalOrder.le_antisym :
  forall {T : Type u} {le : T -> T -> Prop} [TotalOrder le] (x y : T),
    le x y -> le y x -> x = y
check_maxmin_api MaxMinLib.TotalOrder.le_total :
  forall {T : Type u} {le : T -> T -> Prop} [TotalOrder le] (x y : T),
    AUXLib.Sumbool (le x y) (le y x)

check_maxmin_api MaxMinLib.le_total_cases :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le],
    forall x y, le x y \/ le y x

check_maxmin_api MaxMinLib.le_max :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le] (x y : T),
    T

check_maxmin_api MaxMinLib.le_min :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le] (x y : T),
    T

check_maxmin_api MaxMinLib.max_r :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    (x y : T) (h : le x y),
    le_max le x y = y

check_maxmin_api MaxMinLib.max_l :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    (x y : T) (h : le y x),
    le_max le x y = x

check_maxmin_api MaxMinLib.max_comm :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    (x y : T),
    le_max le x y = le_max le y x

check_maxmin_api MaxMinLib.max_assoc :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    (x y z : T),
    le_max le x (le_max le y z) = le_max le (le_max le x y) z

check_maxmin_api MaxMinLib.min_r :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    (x y : T) (h : le x y),
    le_min le x y = x

check_maxmin_api MaxMinLib.min_l :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    (x y : T) (h : le y x),
    le_min le x y = y

check_maxmin_api MaxMinLib.max_object_of_subset :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (X : A -> Prop) (f : A -> T) (a : A),
    Prop

check_maxmin_api MaxMinLib.max_value_of_subset :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (X : A -> Prop) (f : A -> T) (n : T),
    Prop

check_maxmin_api MaxMinLib.max_value_of_subset_with_default :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (X : A -> Prop) (f : A -> T)
    (default : T) (n : T),
    Prop

check_maxmin_api MaxMinLib.max_object_sound :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (a : A),
    max_object_of_subset le P f a ->
    forall b : A, P b -> le (f b) (f a)

check_maxmin_api MaxMinLib.max_object_legal :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (a : A),
    max_object_of_subset le P f a -> P a

check_maxmin_api MaxMinLib.max_default_ge_default :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n : T) (f : A -> T) (P : A -> Prop) (default : T),
    max_value_of_subset_with_default le P f default n -> le default n

check_maxmin_api MaxMinLib.max_object_of_subset_congr :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v},
    Proper (Sets.equiv ==> Eq ==> Eq ==> Iff)
      (max_object_of_subset (T := T) (A := A) le)

check_maxmin_api MaxMinLib.max_value_of_subset_congr :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v},
    Proper (Sets.equiv ==> Eq ==> Eq ==> Iff)
      (max_value_of_subset (T := T) (A := A) le)

check_maxmin_api MaxMinLib.max_value_of_subset_with_default_congr :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v},
    Proper (Sets.equiv ==> Eq ==> Eq ==> Eq ==> Iff)
      (max_value_of_subset_with_default (T := T) (A := A) le)

check_maxmin_api MaxMinLib.max_unique :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f : A -> T) (P : A -> Prop) (n m : T),
    max_value_of_subset le P f n ->
    max_value_of_subset le P f m ->
    n = m

check_maxmin_api MaxMinLib.max_default_unique :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f : A -> T) (P : A -> Prop) (default n m : T),
    max_value_of_subset_with_default le P f default n ->
    max_value_of_subset_with_default le P f default m ->
    n = m

check_maxmin_api MaxMinLib.max_le :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n1 n2 : T),
    max_value_of_subset le P1 f1 n1 ->
    max_value_of_subset le P2 f2 n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    le n1 n2

check_maxmin_api MaxMinLib.max_default_le :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop)
    (default n1 n2 : T),
    max_value_of_subset_with_default le P1 f1 default n1 ->
    max_value_of_subset_with_default le P2 f2 default n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    le n1 n2

check_maxmin_api MaxMinLib.max_eq :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n1 n2 : T),
    max_value_of_subset le P1 f1 n1 ->
    max_value_of_subset le P2 f2 n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f2 a2) (f1 a1)) ->
    n1 = n2

check_maxmin_api MaxMinLib.max_default_eq :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (default n1 n2 : T),
    max_value_of_subset_with_default le P1 f1 default n1 ->
    max_value_of_subset_with_default le P2 f2 default n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f2 a2) (f1 a1)) ->
    n1 = n2

check_maxmin_api MaxMinLib.max_eq_forward' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n : T),
    max_value_of_subset le P1 f1 n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f2 a2) (f1 a1)) ->
    max_value_of_subset le P2 f2 n

check_maxmin_api MaxMinLib.max_eq_forward :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n : T),
    max_value_of_subset le P1 f1 n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f2 a2) (f1 a1)) ->
    max_value_of_subset le P2 f2 n

check_maxmin_api MaxMinLib.max_default_eq_forward' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (default n : T),
    max_value_of_subset_with_default le P1 f1 default n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f2 a2) (f1 a1)) ->
    max_value_of_subset_with_default le P2 f2 default n

check_maxmin_api MaxMinLib.max_default_eq_forward :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (default n : T),
    max_value_of_subset_with_default le P1 f1 default n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f1 a1) (f2 a2)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f2 a2) (f1 a1)) ->
    max_value_of_subset_with_default le P2 f2 default n

check_maxmin_api MaxMinLib.max_mono_incr_bind' :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (g : T -> T) (P : A -> Prop) (n : T),
    max_value_of_subset le P f n ->
    (forall n1 n2, le n1 n2 -> le (g n1) (g n2)) ->
    max_value_of_subset le P (fun a => g (f a)) (g n)

check_maxmin_api MaxMinLib.max_mono_incr_bind :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (h : T -> T) (f g : A -> T) (P : A -> Prop) (n m : T),
    max_value_of_subset le P f n ->
    (forall a, g a = h (f a)) ->
    (forall n1 n2, le n1 n2 -> le (h n1) (h n2)) ->
    m = h n ->
    max_value_of_subset le P g m

check_maxmin_api MaxMinLib.max_object_union_left :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T) (P Q : A -> Prop) (n : T),
    max_object_of_subset le P f a ->
    (forall b, Q b -> le (f b) n) ->
    le n (f a) ->
    max_object_of_subset le (Sets.union P Q) f a

check_maxmin_api MaxMinLib.max_object_union1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a b : A) (f : A -> T) (P Q : A -> Prop),
    max_object_of_subset le P f a ->
    max_object_of_subset le Q f b ->
    le (f b) (f a) ->
    max_object_of_subset le (Sets.union P Q) f a

check_maxmin_api MaxMinLib.max_object_union_right :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T) (P Q : A -> Prop) (n : T),
    (forall b, P b -> le (f b) n) ->
    max_object_of_subset le Q f a ->
    le n (f a) ->
    max_object_of_subset le (Sets.union P Q) f a

check_maxmin_api MaxMinLib.max_object_union2 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a b : A) (f : A -> T) (P Q : A -> Prop),
    max_object_of_subset le P f a ->
    max_object_of_subset le Q f b ->
    le (f a) (f b) ->
    max_object_of_subset le (Sets.union P Q) f b

check_maxmin_api MaxMinLib.max_object_union :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a b : A) (f : A -> T) (P Q : A -> Prop),
    max_object_of_subset le P f a ->
    max_object_of_subset le Q f b ->
    max_object_of_subset le (Sets.union P Q) f a \/
    max_object_of_subset le (Sets.union P Q) f b

check_maxmin_api MaxMinLib.max_union' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q : A -> Prop),
    max_value_of_subset le P f n ->
    max_value_of_subset le Q f m ->
    max_value_of_subset le (Sets.union P Q) f (le_max le n m)

check_maxmin_api MaxMinLib.max_union :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q R : A -> Prop),
    max_value_of_subset le P f n ->
    max_value_of_subset le Q f m ->
    (forall a, P a \/ Q a <-> R a) ->
    max_value_of_subset le R f (le_max le n m)

check_maxmin_api MaxMinLib.max_default_union' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q : A -> Prop) (default : T),
    max_value_of_subset_with_default le P f default n ->
    max_value_of_subset_with_default le Q f default m ->
    max_value_of_subset_with_default le (Sets.union P Q) f default (le_max le n m)

check_maxmin_api MaxMinLib.max_default_union :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q R : A -> Prop) (default : T),
    max_value_of_subset_with_default le P f default n ->
    max_value_of_subset_with_default le Q f default m ->
    (forall a, P a \/ Q a <-> R a) ->
    max_value_of_subset_with_default le R f default (le_max le n m)

check_maxmin_api MaxMinLib.max_object_1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T),
    max_object_of_subset le (Sets.singleton a) f a

check_maxmin_api MaxMinLib.max_empty :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T),
    Sets.equiv (max_value_of_subset le (Sets.empty : A -> Prop) f)
      (Sets.empty : T -> Prop)

check_maxmin_api MaxMinLib.max_1' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T),
    max_value_of_subset le (Sets.singleton a) f (f a)

check_maxmin_api MaxMinLib.max_1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (P : A -> Prop) (f : A -> T),
    (forall a0, P a0 <-> a = a0) ->
    max_value_of_subset le P f (f a)

check_maxmin_api MaxMinLib.max_singleton :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T),
    Sets.equiv (max_value_of_subset le (Sets.singleton a) f) (Sets.singleton (f a))

check_maxmin_api MaxMinLib.max_default_1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T) (default : T),
    max_value_of_subset_with_default le (Sets.singleton a) f default
      (le_max le (f a) default)

check_maxmin_api MaxMinLib.max_union_1_right' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n : T) (a : A) (f : A -> T) (P : A -> Prop),
    max_value_of_subset le P f n ->
    max_value_of_subset le (Sets.union P (Sets.singleton a)) f (le_max le n (f a))

check_maxmin_api MaxMinLib.max_union_1_right :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (a : A) (f : A -> T) (P Q : A -> Prop),
    max_value_of_subset le P f n ->
    m = f a ->
    (forall b, Q b <-> P b \/ a = b) ->
    max_value_of_subset le Q f (le_max le n (f a))

check_maxmin_api MaxMinLib.max_default_union_1_right' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n : T) (a : A) (f : A -> T) (P : A -> Prop) (default : T),
    max_value_of_subset_with_default le P f default n ->
    max_value_of_subset_with_default le (Sets.union P (Sets.singleton a)) f default
      (le_max le n (f a))

check_maxmin_api MaxMinLib.max_default_union_1_right :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (a : A) (f : A -> T) (P Q : A -> Prop) (default : T),
    max_value_of_subset_with_default le P f default n ->
    m = f a ->
    (forall b, Q b <-> P b \/ a = b) ->
    max_value_of_subset_with_default le Q f default (le_max le n m)

check_maxmin_api MaxMinLib.max_default_default_inv :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (n : T) (f : A -> T) (P : A -> Prop) (default : T),
    max_value_of_subset_with_default le P f default n ->
    Sets.equiv P (Sets.empty : A -> Prop) ->
    n = default

check_maxmin_api MaxMinLib.max_default_default' :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (default : T),
    Sets.equiv P (Sets.empty : A -> Prop) ->
    max_value_of_subset_with_default le P f default default

check_maxmin_api MaxMinLib.max_default_default :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (default : T),
    (forall a, ¬ P a) ->
    max_value_of_subset_with_default le P f default default

check_maxmin_api MaxMinLib.min_object_of_subset :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (X : A -> Prop) (f : A -> T) (a : A),
    Prop

check_maxmin_api MaxMinLib.min_value_of_subset :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (X : A -> Prop) (f : A -> T) (n : T),
    Prop

check_maxmin_api MaxMinLib.min_value_of_subset_with_default :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (X : A -> Prop) (f : A -> T)
    (default : T) (n : T),
    Prop

check_maxmin_api MaxMinLib.min_object_sound :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (a : A),
    min_object_of_subset le P f a ->
    forall b : A, P b -> le (f a) (f b)

check_maxmin_api MaxMinLib.min_object_legal :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (a : A),
    min_object_of_subset le P f a -> P a

check_maxmin_api MaxMinLib.min_default_le_default :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n : T) (f : A -> T) (P : A -> Prop) (default : T),
    min_value_of_subset_with_default le P f default n -> le n default

check_maxmin_api MaxMinLib.min_object_of_subset_congr :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v},
    Proper (Sets.equiv ==> Eq ==> Eq ==> Iff)
      (min_object_of_subset (T := T) (A := A) le)

check_maxmin_api MaxMinLib.min_value_of_subset_congr :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v},
    Proper (Sets.equiv ==> Eq ==> Eq ==> Iff)
      (min_value_of_subset (T := T) (A := A) le)

check_maxmin_api MaxMinLib.min_value_of_subset_with_default_congr :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v},
    Proper (Sets.equiv ==> Eq ==> Eq ==> Eq ==> Iff)
      (min_value_of_subset_with_default (T := T) (A := A) le)

check_maxmin_api MaxMinLib.min_unique :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f : A -> T) (P : A -> Prop) (n m : T),
    min_value_of_subset le P f n ->
    min_value_of_subset le P f m ->
    n = m

check_maxmin_api MaxMinLib.min_default_unique :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f : A -> T) (P : A -> Prop) (default n m : T),
    min_value_of_subset_with_default le P f default n ->
    min_value_of_subset_with_default le P f default m ->
    n = m

check_maxmin_api MaxMinLib.min_le :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n1 n2 : T),
    min_value_of_subset le P1 f1 n1 ->
    min_value_of_subset le P2 f2 n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    le n2 n1

check_maxmin_api MaxMinLib.min_default_le :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop)
    (default n1 n2 : T),
    min_value_of_subset_with_default le P1 f1 default n1 ->
    min_value_of_subset_with_default le P2 f2 default n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    le n2 n1

check_maxmin_api MaxMinLib.min_eq :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n1 n2 : T),
    min_value_of_subset le P1 f1 n1 ->
    min_value_of_subset le P2 f2 n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f1 a1) (f2 a2)) ->
    n1 = n2

check_maxmin_api MaxMinLib.min_default_eq :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (default n1 n2 : T),
    min_value_of_subset_with_default le P1 f1 default n1 ->
    min_value_of_subset_with_default le P2 f2 default n2 ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f1 a1) (f2 a2)) ->
    n1 = n2

check_maxmin_api MaxMinLib.min_eq_forward' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n : T),
    min_value_of_subset le P1 f1 n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f1 a1) (f2 a2)) ->
    min_value_of_subset le P2 f2 n

check_maxmin_api MaxMinLib.min_eq_forward :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (n : T),
    min_value_of_subset le P1 f1 n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f1 a1) (f2 a2)) ->
    min_value_of_subset le P2 f2 n

check_maxmin_api MaxMinLib.min_default_eq_forward' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (default n : T),
    min_value_of_subset_with_default le P1 f1 default n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f1 a1) (f2 a2)) ->
    min_value_of_subset_with_default le P2 f2 default n

check_maxmin_api MaxMinLib.min_default_eq_forward :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (f1 f2 : A -> T) (P1 P2 : A -> Prop) (default n : T),
    min_value_of_subset_with_default le P1 f1 default n ->
    (forall a1, P1 a1 -> exists a2, P2 a2 /\ le (f2 a2) (f1 a1)) ->
    (forall a2, P2 a2 -> exists a1, P1 a1 /\ le (f1 a1) (f2 a2)) ->
    min_value_of_subset_with_default le P2 f2 default n

check_maxmin_api MaxMinLib.min_mono_incr_bind' :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (g : T -> T) (P : A -> Prop) (n : T),
    min_value_of_subset le P f n ->
    (forall n1 n2, le n1 n2 -> le (g n1) (g n2)) ->
    min_value_of_subset le P (fun a => g (f a)) (g n)

check_maxmin_api MaxMinLib.min_mono_incr_bind :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (h : T -> T) (f g : A -> T) (P : A -> Prop) (n m : T),
    min_value_of_subset le P f n ->
    (forall a, g a = h (f a)) ->
    (forall n1 n2, le n1 n2 -> le (h n1) (h n2)) ->
    m = h n ->
    min_value_of_subset le P g m

check_maxmin_api MaxMinLib.min_object_union_left :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T) (P Q : A -> Prop) (n : T),
    min_object_of_subset le P f a ->
    (forall b, Q b -> le n (f b)) ->
    le (f a) n ->
    min_object_of_subset le (Sets.union P Q) f a

check_maxmin_api MaxMinLib.min_object_union1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a b : A) (f : A -> T) (P Q : A -> Prop),
    min_object_of_subset le P f a ->
    min_object_of_subset le Q f b ->
    le (f a) (f b) ->
    min_object_of_subset le (Sets.union P Q) f a

check_maxmin_api MaxMinLib.min_object_union_right :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T) (P Q : A -> Prop) (n : T),
    (forall b, P b -> le n (f b)) ->
    min_object_of_subset le Q f a ->
    le (f a) n ->
    min_object_of_subset le (Sets.union P Q) f a

check_maxmin_api MaxMinLib.min_object_union2 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a b : A) (f : A -> T) (P Q : A -> Prop),
    min_object_of_subset le P f a ->
    min_object_of_subset le Q f b ->
    le (f b) (f a) ->
    min_object_of_subset le (Sets.union P Q) f b

check_maxmin_api MaxMinLib.min_object_union :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a b : A) (f : A -> T) (P Q : A -> Prop),
    min_object_of_subset le P f a ->
    min_object_of_subset le Q f b ->
    min_object_of_subset le (Sets.union P Q) f a \/
    min_object_of_subset le (Sets.union P Q) f b

check_maxmin_api MaxMinLib.min_union' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q : A -> Prop),
    min_value_of_subset le P f n ->
    min_value_of_subset le Q f m ->
    min_value_of_subset le (Sets.union P Q) f (le_min le n m)

check_maxmin_api MaxMinLib.min_union :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q R : A -> Prop),
    min_value_of_subset le P f n ->
    min_value_of_subset le Q f m ->
    (forall a, P a \/ Q a <-> R a) ->
    min_value_of_subset le R f (le_min le n m)

check_maxmin_api MaxMinLib.min_default_union' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q : A -> Prop) (default : T),
    min_value_of_subset_with_default le P f default n ->
    min_value_of_subset_with_default le Q f default m ->
    min_value_of_subset_with_default le (Sets.union P Q) f default (le_min le n m)

check_maxmin_api MaxMinLib.min_default_union :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (f : A -> T) (P Q R : A -> Prop) (default : T),
    min_value_of_subset_with_default le P f default n ->
    min_value_of_subset_with_default le Q f default m ->
    (forall a, P a \/ Q a <-> R a) ->
    min_value_of_subset_with_default le R f default (le_min le n m)

check_maxmin_api MaxMinLib.min_object_1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T),
    min_object_of_subset le (Sets.singleton a) f a

check_maxmin_api MaxMinLib.min_empty :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T),
    Sets.equiv (min_value_of_subset le (Sets.empty : A -> Prop) f)
      (Sets.empty : T -> Prop)

check_maxmin_api MaxMinLib.min_1' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T),
    min_value_of_subset le (Sets.singleton a) f (f a)

check_maxmin_api MaxMinLib.min_1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (P : A -> Prop) (f : A -> T),
    (forall a0, P a0 <-> a = a0) ->
    min_value_of_subset le P f (f a)

check_maxmin_api MaxMinLib.min_singleton :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T),
    Sets.equiv (min_value_of_subset le (Sets.singleton a) f) (Sets.singleton (f a))

check_maxmin_api MaxMinLib.min_default_1 :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (a : A) (f : A -> T) (default : T),
    min_value_of_subset_with_default le (Sets.singleton a) f default
      (le_min le (f a) default)

check_maxmin_api MaxMinLib.min_union_1_right' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n : T) (a : A) (f : A -> T) (P : A -> Prop),
    min_value_of_subset le P f n ->
    min_value_of_subset le (Sets.union P (Sets.singleton a)) f (le_min le n (f a))

check_maxmin_api MaxMinLib.min_union_1_right :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (a : A) (f : A -> T) (P Q : A -> Prop),
    min_value_of_subset le P f n ->
    m = f a ->
    (forall b, Q b <-> P b \/ a = b) ->
    min_value_of_subset le Q f (le_min le n (f a))

check_maxmin_api MaxMinLib.min_default_union_1_right' :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n : T) (a : A) (f : A -> T) (P : A -> Prop) (default : T),
    min_value_of_subset_with_default le P f default n ->
    min_value_of_subset_with_default le (Sets.union P (Sets.singleton a)) f default
      (le_min le n (f a))

check_maxmin_api MaxMinLib.min_default_union_1_right :
  forall {T : Type u} (le : T -> T -> Prop) [TotalOrder le]
    {A : Type v} (n m : T) (a : A) (f : A -> T) (P Q : A -> Prop) (default : T),
    min_value_of_subset_with_default le P f default n ->
    m = f a ->
    (forall b, Q b <-> P b \/ a = b) ->
    min_value_of_subset_with_default le Q f default (le_min le n m)

check_maxmin_api MaxMinLib.min_default_default_inv :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (n : T) (f : A -> T) (P : A -> Prop) (default : T),
    min_value_of_subset_with_default le P f default n ->
    Sets.equiv P (Sets.empty : A -> Prop) ->
    n = default

check_maxmin_api MaxMinLib.min_default_default' :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (default : T),
    Sets.equiv P (Sets.empty : A -> Prop) ->
    min_value_of_subset_with_default le P f default default

check_maxmin_api MaxMinLib.min_default_default :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (P : A -> Prop) (default : T),
    (forall a, ¬ P a) ->
    min_value_of_subset_with_default le P f default default

check_maxmin_api MaxMinLib.max_mono_decr_bind' :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (g : T -> T) (P : A -> Prop) (n : T),
    max_value_of_subset le P f n ->
    (forall n1 n2, le n1 n2 -> le (g n2) (g n1)) ->
    min_value_of_subset le P (fun a => g (f a)) (g n)

check_maxmin_api MaxMinLib.max_mono_decr_bind :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (h : T -> T) (f g : A -> T) (P : A -> Prop) (n m : T),
    max_value_of_subset le P f n ->
    (forall a, g a = h (f a)) ->
    (forall n1 n2, le n1 n2 -> le (h n2) (h n1)) ->
    m = h n ->
    min_value_of_subset le P g m

check_maxmin_api MaxMinLib.min_mono_decr_bind' :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (f : A -> T) (g : T -> T) (P : A -> Prop) (n : T),
    min_value_of_subset le P f n ->
    (forall n1 n2, le n1 n2 -> le (g n2) (g n1)) ->
    max_value_of_subset le P (fun a => g (f a)) (g n)

check_maxmin_api MaxMinLib.min_mono_decr_bind :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (h : T -> T) (f g : A -> T) (P : A -> Prop) (n m : T),
    min_value_of_subset le P f n ->
    (forall a, g a = h (f a)) ->
    (forall n1 n2, le n1 n2 -> le (h n2) (h n1)) ->
    m = h n ->
    max_value_of_subset le P g m

check_maxmin_api MaxMinLib.min_exists_union_l :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (n m : T) (f : A -> T) (P Q : A -> Prop),
    (exists a, P a /\ f a = n) ->
    min_value_of_subset le (Sets.union P Q) f m ->
    le m n

check_maxmin_api MaxMinLib.min_exists_union_r :
  forall {T : Type u} (le : T -> T -> Prop)
    {A : Type v} (n m : T) (f : A -> T) (P Q : A -> Prop),
    (exists a, Q a /\ f a = n) ->
    min_value_of_subset le (Sets.union P Q) f m ->
    le m n

check_maxmin_api MaxMinLib.Z_le_total :
  forall (x y : Int),
    AUXLib.Sumbool (x <= y) (y <= x)

check_maxmin_api MaxMinLib.max_n_in_range :
  forall (Q : Int -> Prop) (K : Int),
    0 <= K ->
    (exists n, (0 <= n /\ n <= K) /\ Q n) ->
    exists m, Q m /\ (0 <= m /\ m <= K) /\
      (forall k, 0 <= k /\ k <= K -> Q k -> k <= m)

check_maxmin_api MaxMinLib.min_n_in_range :
  forall (Q : Int -> Prop) (K : Int),
    0 <= K ->
    (exists n, (0 <= n /\ n <= K) /\ Q n) ->
    exists m, Q m /\ (0 <= m /\ m <= K) /\
      (forall k, 0 <= k /\ k <= K -> Q k -> m <= k)

check_maxmin_api MaxMinLib.Zle_TotalOrder :
  TotalOrder (fun x y : Int => x <= y)

check_maxmin_api MaxMinLib.Nat_le_total :
  forall (x y : Nat),
    AUXLib.Sumbool (x <= y) (y <= x)

check_maxmin_api MaxMinLib.min_nonempty_exists :
  forall {A : Type u} (f : A -> Nat) (P : A -> Prop),
    (exists a, P a) ->
    exists b, min_value_of_subset Nat.le P f b

check_maxmin_api MaxMinLib.min_union_iff :
  forall {A : Type u} (f : A -> Nat) (P Q : A -> Prop),
    Sets.equiv
      (min_value_of_subset Nat.le (Sets.union P Q) f)
      (min_value_of_subset Nat.le
        (Sets.union (min_value_of_subset Nat.le P f)
          (min_value_of_subset Nat.le Q f)) id)

check_maxmin_api MaxMinLib.NatLe_TotalOrder :
  TotalOrder (fun x y : Nat => x <= y)

check_maxmin_api MaxMinLib.Nat_op_le :
  Option Nat -> Option Nat -> Prop

check_maxmin_api MaxMinLib.Nat_op_plus :
  Option Nat -> Option Nat -> Option Nat

check_maxmin_api MaxMinLib.Nat_op_min :
  forall (x y : Option Nat),
    Option Nat

check_maxmin_api MaxMinLib.Nat_op_le_refl :
  forall (x : Option Nat),
    Nat_op_le x x

check_maxmin_api MaxMinLib.Nat_op_le_trans :
  forall (x y z : Option Nat),
    Nat_op_le x y -> Nat_op_le y z -> Nat_op_le x z

check_maxmin_api MaxMinLib.Nat_op_le_antisym :
  forall (x y : Option Nat),
    Nat_op_le x y -> Nat_op_le y x -> x = y

check_maxmin_api MaxMinLib.Nat_op_le_total :
  forall (x y : Option Nat),
    AUXLib.Sumbool (Nat_op_le x y) (Nat_op_le y x)

check_maxmin_api MaxMinLib.Nat_op_le_TotalOrder :
  TotalOrder Nat_op_le

check_maxmin_api MaxMinLib.Z_op_le :
  Option Int -> Option Int -> Prop

check_maxmin_api MaxMinLib.Z_op_plus :
  Option Int -> Option Int -> Option Int

check_maxmin_api MaxMinLib.Z_op_min :
  Option Int -> Option Int -> Option Int

check_maxmin_api MaxMinLib.Z_op_le_refl :
  forall (x : Option Int),
    Z_op_le x x

check_maxmin_api MaxMinLib.Z_op_le_trans :
  forall (x y z : Option Int),
    Z_op_le x y -> Z_op_le y z -> Z_op_le x z

check_maxmin_api MaxMinLib.Z_op_le_antisym :
  forall (x y : Option Int),
    Z_op_le x y -> Z_op_le y x -> x = y

check_maxmin_api MaxMinLib.Z_op_le_total :
  forall (x y : Option Int),
    AUXLib.Sumbool (Z_op_le x y) (Z_op_le y x)

check_maxmin_api MaxMinLib.Z_op_le_TotalOrder :
  TotalOrder Z_op_le

check_maxmin_api MaxMinLib.Z_op_plus_mono :
  forall (x1 x2 y1 y2 : Option Int),
    Z_op_le x1 x2 -> Z_op_le y1 y2 ->
    Z_op_le (Z_op_plus x1 y1) (Z_op_plus x2 y2)

check_maxmin_api MaxMinLib.Z_op_none_le_iff :
  forall (x : Option Int),
    Z_op_le none x <-> x = none

check_maxmin_api MaxMinLib.Z_op_le_ge_cases :
  forall (x y : Option Int),
    Z_op_le x y \/ Z_op_le y x

check_maxmin_api MaxMinLib.Z_op_plus_O_r :
  forall (x : Option Int),
    Z_op_plus x (some 0) = x

check_maxmin_api MaxMinLib.Z_op_plus_O_l :
  forall (x : Option Int),
    Z_op_plus (some 0) x = x

check_maxmin_api MaxMinLib.Z_op_plus_none_r :
  forall (x : Option Int),
    Z_op_plus x none = none

check_maxmin_api MaxMinLib.Z_op_plus_comm :
  forall (x y : Option Int),
    Z_op_plus x y = Z_op_plus y x

check_maxmin_api MaxMinLib.Z_op_plus_assoc :
  forall (x y z : Option Int),
    Z_op_plus x (Z_op_plus y z) = Z_op_plus (Z_op_plus x y) z

check_maxmin_api MaxMinLib.Z_op_min_none_r :
  forall (x : Option Int),
    Z_op_min x none = x

check_maxmin_api MaxMinLib.Z_op_min_le_l :
  forall (x : Option Int),
    Z_op_min none x = x

check_maxmin_api MaxMinLib.Z_op_le_none_r :
  forall (x : Option Int),
    Z_op_le x none

check_maxmin_api MaxMinLib.Z_op_le_min_l :
  forall (x y : Option Int),
    Z_op_le x y -> Z_op_min x y = x

check_maxmin_api MaxMinLib.Z_op_le_min_r :
  forall (x y : Option Int),
    Z_op_le y x -> Z_op_min x y = y

check_maxmin_api MaxMinLib.Z_op_le_min_imply :
  forall (x y z : Option Int),
    Z_op_le x y -> Z_op_le x z -> Z_op_le x (Z_op_min y z)

check_maxmin_api MaxMinLib.Z_op_le_min_le_l :
  forall (x y : Option Int),
    Z_op_le (Z_op_min x y) x

check_maxmin_api MaxMinLib.Z_op_le_min_le_r :
  forall (x y : Option Int),
    Z_op_le (Z_op_min x y) y

check_maxmin_api MaxMinLib.Z_op_finite_min :
  forall {A : Type u} (f : A -> Option Int) (P : A -> Prop)
    (xs : List A) (x : A),
    x ∈ xs -> P x -> (forall y, P y -> y ∈ xs) ->
    exists m, min_object_of_subset Z_op_le P f m

end MaxMinLibTests
