import GraphLib.directed.dfstree
import GraphLibTests.RootedTreeBehavior
import Lean

namespace GraphLibTests.DfsTree
open GraphLib GraphLib.directed.rootedtree GraphLib.directed.dfstree Lean
universe u v w
#check GraphLib.directed.dfstree.dfn_valid
#check GraphLib.directed.dfstree.dfn_valid_offspring
#check GraphLib.directed.dfstree.dfn_valid_offspring'
#check GraphLib.directed.dfstree.offspring_reachable_gt

section Contracts
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] {g : G} {dfn : V -> Nat}
example : dfn_valid g dfn = (∀ x y, step g x y -> dfn x < dfn y) := rfl
example (h : dfn_valid g dfn) (x y : V) : offspring g x y -> dfn x ≤ dfn y := dfn_valid_offspring (dfnv := h) x y
example (h : dfn_valid g dfn) (x y : V) : x ≠ y -> offspring g x y -> dfn x < dfn y :=
  dfn_valid_offspring' (dfnv := h) x y
example (h : dfn_valid g dfn) (x y : V) : offspring g x y -> reachable_dfn_gt dfn (dfn x) g x y :=
  offspring_reachable_gt (dfnv := h) x y
end Contracts

private def binderKinds : Expr -> List BinderInfo
  | .forallE _ _ body k => k :: binderKinds body
  | _ => []
run_cmd do
  let i := BinderInfo.implicit
  let c := BinderInfo.instImplicit
  let e := BinderInfo.default
  for (name, expected) in [
      (``dfn_valid, [i,i,i,c,e,e]),
      (``dfn_valid_offspring, [i,i,i,c,i,i,i,e,e,e]),
      (``dfn_valid_offspring', [i,i,i,c,i,i,i,e,e,e,e]),
      (``offspring_reachable_gt, [i,i,i,c,i,i,i,e,e,e])] do
    unless binderKinds (← getConstInfo name).type == expected do throwError "binder mismatch: {name}"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"

open GraphLibTests.RootedTreeBehavior
private theorem numbering : dfn_valid () (fun x : Nat => 2 * x) := by
  intro x y hs
  have := step_shape hs
  change 2 * x < 2 * y
  omega
example : (fun x : Nat => 2*x) 0 ≤ (fun x : Nat => 2*x) 2 := dfn_valid_offspring (dfnv := numbering) 0 2 reach02
example : (fun x : Nat => 2*x) 0 < (fun x : Nat => 2*x) 2 :=
  dfn_valid_offspring' (dfnv := numbering) 0 2 (by decide) reach02
example : reachable_dfn_gt (fun x : Nat => 2*x) 0 () 0 2 := offspring_reachable_gt (dfnv := numbering) 0 2 reach02
example : reachable_dfn_gt (fun x : Nat => 2*x) 2 () 1 2 := offspring_reachable_gt (dfnv := numbering) 1 2 reach12
example : reachable_dfn_gt (fun x : Nat => 2*x) 84 () 42 42 := offspring_reachable_gt (dfnv := numbering) 42 42 ⟨0, rfl⟩
example : ¬dfn_valid () (fun _ : Nat => 0) := fun h => Nat.lt_irrefl 0 (h 0 1 ⟨0, edge01⟩)
example : ¬((fun x : Nat => 2*x) 0 < (fun x : Nat => 2*x) 0) := Nat.lt_irrefl _

#print axioms GraphLib.directed.dfstree.offspring_reachable_gt
end GraphLibTests.DfsTree
