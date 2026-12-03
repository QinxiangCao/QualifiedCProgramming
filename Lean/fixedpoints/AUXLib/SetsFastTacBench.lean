import AUXLib.SetsFastTac
import Lean.Elab.Tactic.Simp

namespace AUXLib.SetsFastTacBench
open Lean Meta Elab Tactic SetsNotation
open scoped SetProd

-- Compare the previous simp-theorem traversal with the new fixed delta reduction.
elab "old_simpl_term " t:term:max : term <= expected => do
  let e ← Term.elabTerm t expected
  let some ext ← getSimpExtension? `sets_unfold_simps | throwError "missing SetsClass simplifier"
  let mut thms ← ext.getTheorems
  for n in [``SetProd.prod, ``SetProd.liftL, ``SetProd.liftR,
            ``SetProd.Prop_SETS_PROD, ``SetProd.lift_SETS_PROD] do
    thms ← thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.simp e ctx).1.expr

macro "lifted_set_sample" : term => do
  let [x,y,z,w,p,q] := [`X,`Y,`Z,`W,`P,`Q].map mkIdent | Macro.throwUnsupported
  `(Sets.included (Sets.union (Sets.union (Sets.intersect $x $y) (Sets.intersect $z $w))
       (Sets.intersect (Sets.prop_inj $p) $x))
     (Sets.intersect (Sets.union $x $z) (Sets.union (Sets.union $y $w) (Sets.prop_inj $q))))

macro "prod_sample" : term => do
  let [a,b,p,q] := [`A,`B,`P,`Q].map mkIdent | Macro.throwUnsupported
  `(Sets.included (((fun _ : $a => $p) × (fun _ : $b => $q) : $a → $b → Prop))
      (Sets.union (((fun _ : $a => $p) × (fun _ : $b => $q) : $a → $b → Prop)) Sets.empty))

-- Re-elaborate the term on each iteration to invoke the selected reducer each time.
local elab "bench200 " label:str t:term : tactic => withMainContext do
  let start ← IO.monoMsNow
  for _ in [:200] do
    discard <| Term.elabTermEnsuringType t (mkSort 0)
  logInfo m!"{label.getString}: {(← IO.monoMsNow) - start} ms"

local elab "time_set_tactic " label:str t:tactic : tactic => do
  let start ← IO.monoMsNow
  evalTactic t
  logInfo m!"{label.getString}: {(← IO.monoMsNow) - start} ms"

section
variable {A B C D : Type} (X Y Z W : A → B → C → D → Prop) (P Q : Prop)
include X Y Z W P Q

set_option maxHeartbeats 0 in
example : True := by
  bench200 "bench_term_old_x200" old_simpl_term lifted_set_sample
  bench200 "bench_term_fast_x200" sets_unfold_fast_term lifted_set_sample
  bench200 "bench_term_fast_with_singleton_x200" sets_unfold_fast_term_with_singleton lifted_set_sample
  trivial

-- The source aborts the goal after unfolding. Assert the residual formula instead.
example (h : ∀ a b c d, ((X a b c d ∧ Y a b c d) ∨ (Z a b c d ∧ W a b c d)) ∨
    (P ∧ X a b c d) → (X a b c d ∨ Z a b c d) ∧ ((Y a b c d ∨ W a b c d) ∨ Q)) :
    lifted_set_sample := by
  time_set_tactic "bench_goal_fast" sets_unfold_fast
  exact h

example (h : lifted_set_sample) : True := by
  time_set_tactic "bench_hyp_fast" sets_unfold_fast_in h
  guard_hyp h :ₛ ∀ a b c d, ((X a b c d ∧ Y a b c d) ∨ (Z a b c d ∧ W a b c d)) ∨
    (P ∧ X a b c d) → (X a b c d ∨ Z a b c d) ∧ ((Y a b c d ∨ W a b c d) ∨ Q)
  trivial

end

section
variable {A B : Type} (P Q : Prop)
include A B P Q
set_option maxHeartbeats 0 in
example : True := by
  bench200 "bench_prod_old_x200" old_simpl_term prod_sample
  bench200 "bench_prod_fast_x200" sets_unfold_fast_term prod_sample
  trivial
end
end AUXLib.SetsFastTacBench
