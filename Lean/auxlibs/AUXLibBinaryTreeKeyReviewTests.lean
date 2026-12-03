import AUXLibBinaryTreeKeyContracts
import AUXLib.SetoidRewrite

set_option warningAsError true
open AUXLib AUXLib.BinaryTree
namespace AUXLibBinaryTreeKeyReviewTests
universe u v

check_key_type CoqOrders.PartialOrder : ∀ {A : Type u} (eq : A → A → Prop)
  [AUXLib.Equivalence eq] (le : A → A → Prop) [CoqOrders.PreOrder le], Prop
check_key_type CoqOrders.Antisymmetric : ∀ (A : Type u) (eq : A → A → Prop)
  [AUXLib.Equivalence eq] (_le : A → A → Prop), Prop
check_key_type CoqOrders.Antisymmetric.antisym : ∀ {A : Type u} {eq : A → A → Prop}
  {equ : AUXLib.Equivalence eq} {le : A → A → Prop} [@CoqOrders.Antisymmetric A eq equ le]
  {x y : A}, le x y → le y x → eq x y
check_key_type KEY_SIG.compare_eq : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N)
  {x y : K.t}, K.compare x y = .eq → K.eq x y
check_key_type CoqOrders.OrderedTypeFullFacts.compare_eq :
  ∀ (O : CoqOrders.OrderedTypeFull.{u}) {x y : O.t}, O.compare x y = .eq → O.eq x y
check_key_type CoqOrders.CompareSpec.CompEq : ∀ {P : Prop} (Q R : Prop),
  P → CoqOrders.CompareSpec P Q R .eq
check_key_type CoqOrders.CompareSpec.CompLt : ∀ (P : Prop) {Q : Prop} (R : Prop),
  Q → CoqOrders.CompareSpec P Q R .lt
check_key_type CoqOrders.CompareSpec.CompGt : ∀ (P Q : Prop) {R : Prop},
  R → CoqOrders.CompareSpec P Q R .gt

section Relations
variable {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N)
example : Reflexive K.le := inferInstance
example : Transitive K.le := inferInstance
example : Transitive K.lt := inferInstance
example (x y z : K.t) (h : K.le x y) (h' : K.le y z) : K.le x z :=
  (inferInstance : Transitive K.le).trans x y z h h'
example (x y : K.t) (h : K.le x y) (h' : K.le y x) : K.eq x y :=
  (inferInstance : CoqOrders.Antisymmetric K.t K.eq K.le).antisym h h'
example (x y : K.t) (h : K.compare x y = .eq) : K.eq x y := K.compare_eq h
example (x x' y : K.t) (P : K.t → K.t → Prop)
    [Proper (K.le ==> K.le ==> Iff) P] (h : K.le x x') (hp : P x y) : P x' y := by
  rel_rw [h] at hp
  exact hp
example (x x' y : K.t) (P : K.t → K.t → Prop)
    [Proper (K.le ==> K.le ==> Iff) P] (h : K.le x x') (hp : P x y) : P x' y := by
  rel_rw [← h]
  exact hp
end Relations

section GenericClasses
variable {A : Type u} (R : A → A → Prop)
example [CoqOrders.PreOrder R] : Reflexive R := inferInstance
example [CoqOrders.PreOrder R] : Transitive R := inferInstance
example [CoqOrders.StrictOrder R] : Transitive R := inferInstance
end GenericClasses

private def badEq (_ _ : Unit) : Prop := False
private def badLe (_ _ : Unit) : Prop := False
example : True := by
  fail_if_success have : CoqOrders.PartialOrder badEq badLe := ⟨fun _ _ => ⟨False.elim, And.left⟩⟩
  fail_if_success have : CoqOrders.Antisymmetric Unit badEq badLe := ⟨fun h _ => h.elim⟩
  fail_if_success have : CoqOrders.PartialOrder Eq badLe := inferInstance
  trivial

section Constructors
open CoqOrders
variable (P Q R : Prop)
example (h : P) : CompareSpec P Q R .eq := CompareSpec.CompEq Q R h
example (h : Q) : CompareSpec P Q R .lt := CompareSpec.CompLt P R h
example (h : R) : CompareSpec P Q R .gt := CompareSpec.CompGt P Q h
example {c : comparison} (h : CompareSpec P Q R c) : P ∨ Q ∨ R := by
  cases h with
  | CompEq h => exact Or.inl h
  | CompLt h => exact Or.inr (Or.inl h)
  | CompGt h => exact Or.inr (Or.inr h)
example {c : comparison} (h : CompareSpec P Q R c) : P ∨ Q ∨ R :=
  match h with
  | .CompEq _ _ h => Or.inl h
  | .CompLt _ _ h => Or.inr (Or.inl h)
  | .CompGt _ _ h => Or.inr (Or.inr h)
end Constructors

open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    for n in [``CoqOrders.PreOrder_Reflexive, ``CoqOrders.PreOrder_Transitive,
        ``CoqOrders.StrictOrder_Transitive] do
      unless ← Meta.isInstance n do throwError "order instance not registered: {n}"
      if (← getSimpTheorems).lemmaNames.contains (.decl n) then
        throwError "source-absent simp: {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unexpected axiom: {ax}"

#print axioms CoqOrders.PreOrder_Reflexive
#print axioms CoqOrders.PreOrder_Transitive
#print axioms CoqOrders.StrictOrder_Transitive
#print axioms KEY_SIG.compare_eq
end AUXLibBinaryTreeKeyReviewTests
