import GraphLib.undirected.undirected_basic
import Lean

namespace GraphLibTests.UndirectedBasic
open GraphLib GraphLib.undirected.undirected_basic Lean
universe u v w

#check GraphLib.undirected.undirected_basic.step_sym'
#check GraphLib.undirected.undirected_basic.reachable_sym
#check GraphLib.undirected.undirected_basic.reachable_without_sym
#check GraphLib.undirected.undirected_basic.reachable_gt_sym
#check GraphLib.undirected.undirected_basic.step_aux_eunique_l
#check GraphLib.undirected.undirected_basic.step_aux_eunique_r

section Contracts
variable {G : Type u} {V : Type v} {E : Type w} {g : G} [Graph G V E] [GValid G]
  [UndirectedGraph G V E] [StepUniqueUndirected G V E]
example (x y : V) : step g x y -> step g y x := step_sym' x y
example (x y : V) : reachable g x y -> reachable g y x := reachable_sym x y
example (e : E) (x y : V) : reachable_without g e x y -> reachable_without g e y x :=
  reachable_without_sym e x y
example (P : V -> Prop) (x y : V) : P x -> reachable_tl P g x y -> reachable_tl P g y x :=
  reachable_gt_sym P x y
example {hg : gvalid g} (u x y : V) (e : E) :
    step_aux g e u x -> step_aux g e u y -> x = y := step_aux_eunique_l (g_valid := hg) u x y e
example {hg : gvalid g} (v x y : V) (e : E) :
    step_aux g e x v -> step_aux g e y v -> x = y := step_aux_eunique_r (g_valid := hg) v x y e
end Contracts

private def binderKinds : Expr -> List BinderInfo
  | .forallE _ _ body kind => kind :: binderKinds body
  | _ => []
run_cmd do
  let i := BinderInfo.implicit
  let c := BinderInfo.instImplicit
  let e := BinderInfo.default
  let base := [i, i, i, i, c, c]
  for (name, kinds) in [
      (``step_sym', base ++ [c, e, e, e]),
      (``reachable_sym, base ++ [c, c, e, e, e]),
      (``reachable_without_sym, base ++ [c, c, e, e, e, e]),
      (``reachable_gt_sym, base ++ [c, c, e, e, e, e, e]),
      (``step_aux_eunique_l, base ++ [c, i, e, e, e, e, e, e]),
      (``step_aux_eunique_r, base ++ [c, i, e, e, e, e, e, e])] do
    unless binderKinds (← getConstInfo name).type == kinds do throwError "binder mismatch: {name}"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

private instance : Graph Unit Bool Unit where
  vvalid _ _ := True
  evalid _ _ := True
  step_aux _ _ x y := x ≠ y
private instance : GValid Unit := ⟨fun _ => True⟩
private instance : UndirectedGraph Unit Bool Unit where
  step_sym _ _ _ _ := Ne.symm
private instance : StepUniqueUndirected Unit Bool Unit where
  step_aux_unique_undirected _ _ x1 y1 x2 y2 _ h1 h2 := by
    change x1 ≠ y1 at h1
    change x2 ≠ y2 at h2
    cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;>
      first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) |
        exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

private theorem forward : step_aux () () false true := by change false ≠ true; decide
example : reachable () true false := reachable_sym false true (step_rt () false true ⟨(), forward⟩)
example : reachable () false false := reachable_sym false false ⟨0, rfl⟩
example : reachable_without () () false false := reachable_without_sym () false false ⟨0, rfl⟩
example : ¬reachable_without () () false true := by
  intro h
  rcases clos_refl_trans_cases Bool (step_without () ()) h with h | ⟨_, ⟨e, _, hn⟩, _⟩
  · cases h
  · exact hn (Subsingleton.elim _ e)

private def onlyTrue (x : Bool) := x = true
example : reachable_tl onlyTrue () false true := step_tl_rt onlyTrue false true ⟨⟨(), forward⟩, rfl⟩
-- Without P at the source, reversing a target-restricted path is not valid.
example : ¬reachable_tl onlyTrue () true false := by
  intro h
  have endpoints : ∀ x y, reachable_tl onlyTrue () x y -> x = y ∨ onlyTrue y := by
    intro x y hr
    induction hr using clos_refl_trans_induction_n1 with
    | hrefl x => exact Or.inl rfl
    | hstep x z y _ hs _ => exact Or.inr hs.2
  rcases endpoints true false h with heq | hp
  · cases heq
  · cases hp
example : reachable_tl (fun _ : Bool => True) () true false :=
  reachable_gt_sym (fun _ => True) false true trivial
    (step_tl_rt (fun _ => True) false true ⟨⟨(), forward⟩, trivial⟩)
example : true = true := step_aux_eunique_l (g := ()) (g_valid := trivial) false true true () forward forward
example : false = false := step_aux_eunique_r (g := ()) (g_valid := trivial) true false false () forward forward

#print axioms GraphLib.undirected.undirected_basic.reachable_gt_sym
end GraphLibTests.UndirectedBasic
