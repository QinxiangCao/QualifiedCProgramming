import SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.dll_queue_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.dll_queue_lib


theorem proof_of_enqueue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.enqueue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_head_zero qhead 0 0 qtail l (by assumption))
  pureIntros
  subst_vars
  unfold store_queue
  Exists retval retval
  simp only [List.nil_append]
  sep_apply (dllseg_len1 retval 0 0 x (by simpa [NULL] using (show retval ≠ 0 by omega)))
  entailer!

theorem proof_of_enqueue_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.enqueue_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_len1 qtail qtailprev p qtailv (by assumption))
  sep_apply (dllseg_len1 p qtail 0 x (by assumption))
  sep_apply (dllseg_dllseg qhead qtail p 0 qtailprev qtail l0 [qtailv])
  sep_apply (dllseg_dllseg qhead p 0 0 qtail p (l0 ++ [qtailv]) [x])
  unfold store_queue
  Exists qhead p
  subst l
  entailer!

theorem proof_of_dequeue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.dequeue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_head_zero qheadnext 0 qhead qtail l PreH1)
  pureIntros
  subst l qheadnext
  unfold store_queue
  Exists 0 0
  rw [dllseg.eq_1]
  entailer!

theorem proof_of_dequeue_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.dequeue_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l
  unfold store_queue
  Exists qhead qtail
  rw [dllseg.eq_2]
  Exists qheadnext
  entailer!

theorem proof_of_enqueue_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.enqueue_entail_wit_1 := by
  LLM_pre_process (first | omega | int_auto)
  unfold store_queue
  Intros h t
  Exists h t
  entailer!

theorem proof_of_enqueue_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.enqueue_entail_wit_2 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_head_neq_destruct_tail qhead 0 0 qtail l PreH1)
  Intros z l0 a
  Exists l0 a qtail qhead 0 z
  entailer!

theorem proof_of_enqueue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.enqueue_return_wit_1 := by
  aggressive_pre_process
  Goal_apply proof_of_enqueue_return_wit_1_split_goal_spatial

theorem proof_of_enqueue_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.enqueue_return_wit_2 := by
  aggressive_pre_process
  Goal_apply proof_of_enqueue_return_wit_2_split_goal_spatial

theorem proof_of_dequeue_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.dequeue_entail_wit_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold store_queue
  Intros h t
  rw [dllseg.eq_2]
  Intros n
  Exists h t n
  entailer!

theorem proof_of_dequeue_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.dequeue_entail_wit_2 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (dllseg_head_neq qheadnext 0 qhead qtail l PreH1)
  Intros n a l0
  Exists qheadnext qtail a n l0
  entailer!

theorem proof_of_dequeue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.dequeue_return_wit_1 := by
  aggressive_pre_process
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial

theorem proof_of_dequeue_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal.dequeue_return_wit_2 := by
  aggressive_pre_process
  Goal_apply proof_of_dequeue_return_wit_2_split_goal_spatial

end SimpleC.EE.QCP_demos_LLM.generated.dll_queue_proof_manual
