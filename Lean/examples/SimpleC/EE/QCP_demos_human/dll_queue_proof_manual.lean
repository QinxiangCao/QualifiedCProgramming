import SimpleC.EE.QCP_demos_human.dll_queue_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.dll_queue_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.dll_queue_lib



theorem proof_of_enqueue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_head_zero q_head 0 0 q_tail l (by assumption))
  pureIntros
  subst_vars
  unfold store_queue
  Exists retval retval
  simp only [List.nil_append]
  sep_apply (dllseg_len1 retval 0 0 x (by simpa [NULL] using (show retval ≠ 0 by omega)))
  entailer!

theorem proof_of_enqueue_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_len1 q_tail q_tail_prev retval q_tail_data (by assumption))
  sep_apply (dllseg_len1 retval q_tail 0 x (by assumption))
  sep_apply (dllseg_dllseg q_head q_tail retval 0 q_tail_prev q_tail l0 [q_tail_data])
  sep_apply (dllseg_dllseg q_head retval 0 0 q_tail retval (l0 ++ [q_tail_data]) [x])
  unfold store_queue
  Exists q_head retval
  subst l
  entailer!

theorem proof_of_dequeue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_head_zero q_head_next 0 q_head q_tail l PreH1)
  pureIntros
  subst l q_head_next
  unfold store_queue
  Exists 0 0
  rw [dllseg.eq_1]
  entailer!

theorem proof_of_dequeue_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l
  unfold store_queue
  Exists q_head_next q_tail
  rw [dllseg.eq_2]
  Exists q_head_next_2
  entailer!

theorem proof_of_enqueue_return_wit_1 : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_return_wit_1 := by
  aggressive_pre_process
  Goal_apply proof_of_enqueue_return_wit_1_split_goal_spatial

theorem proof_of_enqueue_return_wit_2 : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_return_wit_2 := by
  aggressive_pre_process
  Goal_apply proof_of_enqueue_return_wit_2_split_goal_spatial

theorem proof_of_dequeue_return_wit_1 : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_return_wit_1 := by
  aggressive_pre_process
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial

theorem proof_of_dequeue_return_wit_2 : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_return_wit_2 := by
  aggressive_pre_process
  Goal_apply proof_of_dequeue_return_wit_2_split_goal_spatial

theorem proof_of_enqueue_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_which_implies_wit_1 := by
  pre_process
  unfold store_queue
  Intros h t
  Exists t h
  entailer!

theorem proof_of_enqueue_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.dll_queue_goal.enqueue_which_implies_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  pre_process
  sep_apply (dllseg_head_neq_destruct_tail q_head 0 0 q_tail l PreH1)
  Intros z l0 a
  Exists l0 a 0 z
  entailer!

theorem proof_of_dequeue_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_which_implies_wit_1 := by
  pre_process
  unfold store_queue
  Intros h t
  simp only [dllseg]
  Intros h_next
  Exists h 0 t h_next
  entailer!

theorem proof_of_dequeue_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.dll_queue_goal.dequeue_which_implies_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  pre_process
  sep_apply (dllseg_head_neq q_head 0 p q_tail l PreH1)
  Intros z a l0
  Exists l0 a z
  entailer!

end SimpleC.EE.QCP_demos_human.dll_queue_proof_manual
