import SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.sll_queue_lib


theorem proof_of_enqueue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.enqueue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllseg_len1 qtail x retval (by simpa [NULL] using PreH8))
  sep_apply (sllseg_sllseg qhead qtail retval l [x])
  unfold store_queue
  Exists qhead retval retval_data retval_next
  entailer!

theorem proof_of_dequeue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.dequeue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  unfold store_queue
  Exists qheadnext qtail u v
  entailer!

theorem proof_of_init_empty_queue_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.init_empty_queue_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  unfold store_queue
  Exists retval_2 retval_2 retval_data retval_next
  simp only [sllseg]
  entailer!

theorem proof_of_enqueue_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.enqueue_entail_wit_1 := by
  LLM_pre_process (first | omega | int_auto)
  unfold store_queue
  Intros h t u v
  Exists h t u v
  entailer!

theorem proof_of_enqueue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.enqueue_return_wit_1 := by
  right
  intro l q x retval retval_next retval_data qhead qtail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  repeat' first
    | exact proof_of_enqueue_return_wit_1_split_goal_spatial l q x retval retval_next retval_data qhead qtail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
    | exact (proof_of_enqueue_return_wit_1_split_goal_spatial l q x retval retval_next retval_data qhead qtail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs).2
    | exact proof_of_enqueue_return_wit_1_split_goal_spatial l q x retval retval_next retval_data qhead qtail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_dequeue_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.dequeue_entail_wit_1 := by
  LLM_pre_process (first | omega | int_auto)
  unfold store_queue
  Intros h t u v
  simp only [sllseg]
  Intros n
  Exists h t u v n
  entailer!

theorem proof_of_dequeue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.dequeue_return_wit_1 := by
  right
  intro l q p qtail u v qheadnext PreH1 PreH2 PreH3 PreH4 state hs
  repeat' first
    | exact proof_of_dequeue_return_wit_1_split_goal_spatial l q p qtail u v qheadnext PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_dequeue_return_wit_1_split_goal_spatial l q p qtail u v qheadnext PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_dequeue_return_wit_1_split_goal_spatial l q p qtail u v qheadnext PreH1 PreH2 PreH3 PreH4
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_init_empty_queue_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.init_empty_queue_return_wit_1 := by
  right
  intro retval retval_2 retval_next retval_data retval_head retval_tail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  repeat' first
    | exact proof_of_init_empty_queue_return_wit_1_split_goal_spatial retval retval_2 retval_next retval_data retval_head retval_tail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
    | exact (proof_of_init_empty_queue_return_wit_1_split_goal_spatial retval retval_2 retval_next retval_data retval_head retval_tail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs).2
    | exact proof_of_init_empty_queue_return_wit_1_split_goal_spatial retval retval_2 retval_next retval_data retval_head retval_tail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
    | exact hs
    | exact hs.2
    | constructor

end SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual
