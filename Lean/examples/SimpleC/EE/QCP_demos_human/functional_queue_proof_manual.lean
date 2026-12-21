import SimpleC.EE.QCP_demos_human.functional_queue_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.functional_queue_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.functional_queue_lib



theorem proof_of_dequeue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst q_l1
  sep_apply (sll_zero 0 l1 rfl)
  pureIntros
  subst l1
  unfold store_queue
  Exists p_v 0 l ([] : List Int)
  simp only [List.reverse_nil, List.append_nil, sll]
  entailer!

theorem proof_of_enqueue_return_wit_1 : SimpleC.EE.QCP_demos_human.functional_queue_goal.enqueue_return_wit_1 := by
  -- The optional residual split omits the node's non-null fact.
  -- Prove the original VC from ownership of the complete nonempty list.
  left
  pre_process
  unfold store_queue
  Exists q_l1 p_v l1 (x :: l2)
  entailer!
  rw [PreH1]
  simp only [List.reverse_cons, List.append_assoc]

theorem proof_of_dequeue_return_wit_1 : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_return_wit_1 := by
  right
  intro x l q l_2 p_v l1 q_l1 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_dequeue_return_wit_1_split_goal_spatial x l q l_2 p_v l1 q_l1 PreH1 PreH2 state hs
    | exact (proof_of_dequeue_return_wit_1_split_goal_spatial x l q l_2 p_v l1 q_l1 PreH1 PreH2 state hs).2
    | exact proof_of_dequeue_return_wit_1_split_goal_spatial x l q l_2 p_v l1 q_l1 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_enqueue_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.functional_queue_goal.enqueue_which_implies_wit_1 := by
  pre_process
  unfold store_queue
  Intros p1 p2 l1 l2
  Exists l1 l2 p1 p2
  entailer!

theorem proof_of_dequeue_return_wit_2 : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_return_wit_2 := by
  left
  pre_process
  subst l1
  simp only [List.cons_append, List.cons.injEq] at PreH3
  rcases PreH3 with ⟨rfl, rfl⟩
  unfold store_queue
  Exists p_v q_l2 l1_tail l2
  entailer!

theorem proof_of_dequeue_partial_solve_wit_3_pure : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_partial_solve_wit_3_pure := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  pre_process
  subst q_l1
  sep_apply (sll_zero 0 l1 rfl)
  Intros
  subst l1
  entailer! <;>
    (subst l2; simp at PreH2; exact PreH2.symm)

theorem proof_of_dequeue_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_which_implies_wit_1 := by
  pre_process
  unfold store_queue
  Intros p1 p2 l1 l2
  Exists l1 l2 p1 p2
  entailer!

theorem proof_of_dequeue_which_implies_wit_3 : SimpleC.EE.QCP_demos_human.functional_queue_goal.dequeue_which_implies_wit_3 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  pre_process
  sep_apply (sll_not_zero q_l1 l1 PreH1)
  Intros y a l0
  Exists a l0
  simp only [sll]
  Exists y
  entailer!

end SimpleC.EE.QCP_demos_human.functional_queue_proof_manual
