import SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.functional_queue_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.functional_queue_lib


theorem proof_of_dequeue_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero ql1 l1 (by simpa [NULL] using PreH1))
  pureIntros
  subst l1
  simp only [List.nil_append] at PreH2
  entailer!

theorem proof_of_dequeue_entail_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_entail_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero ql1 l1 (by simpa [NULL] using PreH1))
  entailer!

theorem proof_of_dequeue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  unfold store_queue
  Exists p_v ql2 l1_tail l2
  simp only [List.cons_append, List.cons.injEq] at PreH1
  entailer!

theorem proof_of_enqueue_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.enqueue_entail_wit_1 := by
  left
  pre_process
  unfold store_queue
  Intros ql1 ql2 l1 l2
  Exists ql1 ql2 l1 l2
  entailer!

theorem proof_of_enqueue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.enqueue_return_wit_1 := by
  -- The optional residual split omits the node's non-null fact.
  -- Prove the original VC from ownership of the complete nonempty list.
  left
  pre_process
  unfold store_queue
  Exists ql1 p_v l1 (x :: l2)
  entailer!
  rw [PreH1]
  simp only [List.reverse_cons, List.append_assoc]

theorem proof_of_dequeue_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_entail_wit_1 := by
  left
  pre_process
  unfold store_queue
  Intros ql1 ql2 l1 l2
  Exists ql1 ql2 l1 l2
  entailer!

theorem proof_of_dequeue_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_entail_wit_2 := by
  right
  intro x l l_2 ql1 l1 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_dequeue_entail_wit_2_split_goal_1 x l l_2 ql1 l1 PreH1 PreH2 state hs
    | exact (proof_of_dequeue_entail_wit_2_split_goal_1 x l l_2 ql1 l1 PreH1 PreH2 state hs).2
    | exact proof_of_dequeue_entail_wit_2_split_goal_1 x l l_2 ql1 l1 PreH1 PreH2
    | exact proof_of_dequeue_entail_wit_2_split_goal_spatial x l l_2 ql1 l1 PreH1 PreH2 state hs
    | exact (proof_of_dequeue_entail_wit_2_split_goal_spatial x l l_2 ql1 l1 PreH1 PreH2 state hs).2
    | exact proof_of_dequeue_entail_wit_2_split_goal_spatial x l l_2 ql1 l1 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_dequeue_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_entail_wit_3 := by
  left
  pre_process
  cases l1 with
  | nil =>
    simp only [sll]
    entailer!
  | cons a tail =>
    simp only [List.cons_append, List.cons.injEq] at PreH2
    rcases PreH2 with ⟨ha, ht⟩
    subst a
    Exists ql1 ql2 tail l2
    entailer!

theorem proof_of_dequeue_entail_wit_4_1 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_entail_wit_4_1 := by
  left
  pre_process
  rw [← PreH1]
  Exists ql1 0 l ([] : List Int)
  simp only [List.reverse_nil, List.append_nil, sll.eq_1]
  entailer!

theorem proof_of_dequeue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_goal.dequeue_return_wit_1 := by
  aggressive_pre_process
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial

end SimpleC.EE.QCP_demos_LLM.generated.functional_queue_proof_manual
