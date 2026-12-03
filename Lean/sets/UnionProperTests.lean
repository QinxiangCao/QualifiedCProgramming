import SetsClass.SetsClass
import AUXLib.SetoidRewrite

set_option warningAsError true
open AUXLib
universe u i j

section Abstract
variable {T : Type u} [Sets.SETS.{u,i,j} T] [SETS_Properties T]
example : Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv) (@Sets.union T _) := inferInstance
example : Proper (Sets.included ==> Sets.included ==> Sets.included) (@Sets.union T _) := inferInstance
example (x y z : T) (hx : Sets.included x z) (hy : Sets.included y z) :
    Sets.included (Sets.union x y) z := Sets_union_included x y z hx hy
example (x x' y z : T) (h : Sets.equiv x x') :
    Sets.equiv (Sets.union (Sets.union x y) z) (Sets.union (Sets.union x' y) z) := by
  rel_rw [h]
  exact Sets_equiv_refl _
example (x x' y z : T) (h : Sets.equiv x x') :
    Sets.equiv (Sets.union z (Sets.union y x)) (Sets.union z (Sets.union y x')) := by
  rel_rw [← h]
  exact Sets_equiv_refl _
example (P : T → Prop) [Proper (Sets.included ==> Iff) P]
    (x x' y z : T) (h : Sets.included x x') (hp : P (Sets.union (Sets.union x y) z)) :
    P (Sets.union (Sets.union x' y) z) := by
  rel_rw [h] at hp
  exact hp
end Abstract

open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    for n in [``Sets_union_mono, ``Sets_union_congr] do
      unless ← Meta.isInstance n do throwError "union instance not registered: {n}"
    for n in [``Sets_union_included, ``Sets_union_mono, ``Sets_union_congr] do
      if (← getSimpTheorems).lemmaNames.contains (.decl n) then
        throwError "source-absent simp: {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unexpected axiom: {ax}"

#print axioms Sets_union_mono
#print axioms Sets_union_congr
