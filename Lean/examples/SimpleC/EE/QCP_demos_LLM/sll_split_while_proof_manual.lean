import SimpleC.EE.QCP_demos_LLM.sll_split_while_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.sll_split_while_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

open MonadLib MonadLib.StateRelMonad MonadLib.Examples.mergesort

theorem proof_of_split_while_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst l
  exact split_rel_eval_xnotnil x_data l1_new l1 l2 MonadLib.StateRelMonad.ATrue X PreH1

theorem proof_of_split_while_entail_wit_5_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_5_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst l
  unfold split_rec_rel at PreH1
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (x_data2 :: l1_new, l2, x_data :: l1))] at PreH1
  simp only [split_rec_rel_f] at PreH1
  state_prog_nf in PreH1
  have hreverse :
      (fun p : List Int × List Int => StateRelMonad.bind (reversepair p) reversepair) =
      (fun p => StateRelMonad.ret p) := by
    funext pair
    exact StateRelMonad.program_eq_of_equiv (bind_2_reversepair_equiv_Id pair)
  rw [hreverse] at PreH1
  state_prog_nf in PreH1
  exact PreH1

theorem proof_of_split_while_entail_wit_6_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_6_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l_new PreH1)
  pureIntros
  subst l_new
  unfold split_rec_rel at PreH2 ⊢
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (([] : List Int), l2, x_data :: l1))] at PreH2
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (([] : List Int), x_data :: l1, l2))]
  simp only [split_rec_rel_f] at PreH2 ⊢
  state_prog_nf in PreH2
  entailer_with (exact PreH2)

theorem proof_of_split_while_entail_wit_6_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_6_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l_new PreH1)
  entailer!

theorem proof_of_split_while_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  pureIntros
  subst l
  entailer!
  apply highstependret_derive (P' := fun _ => MonadLib.StateRelMonad.ATrue)
  · exact split_rec_rel_eval_xnil l1 l2 MonadLib.StateRelMonad.ATrue
  · exact PreH2

theorem proof_of_split_while_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  entailer!

theorem proof_of_split_while_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_3 := by
  right
  intro X x l l1 l2 l1_new x_data PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_split_while_entail_wit_3_split_goal_1 X x l l1 l2 l1_new x_data PreH1 PreH2 PreH3 state hs
    | exact (proof_of_split_while_entail_wit_3_split_goal_1 X x l l1 l2 l1_new x_data PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_split_while_entail_wit_3_split_goal_1 X x l l1 l2 l1_new x_data PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_while_entail_wit_5 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_5 := by
  right
  intro X x l l1 l2 l1_new x_data x_data2 PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_split_while_entail_wit_5_split_goal_1 X x l l1 l2 l1_new x_data x_data2 PreH1 PreH2 PreH3 state hs
    | exact (proof_of_split_while_entail_wit_5_split_goal_1 X x l l1 l2 l1_new x_data x_data2 PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_split_while_entail_wit_5_split_goal_1 X x l l1 l2 l1_new x_data x_data2 PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_while_entail_wit_6_2 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_entail_wit_6_2 := by
  right
  intro X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4 state hs
  repeat' first
    | exact proof_of_split_while_entail_wit_6_2_split_goal_1 X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_split_while_entail_wit_6_2_split_goal_1 X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_split_while_entail_wit_6_2_split_goal_1 X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4
    | exact proof_of_split_while_entail_wit_6_2_split_goal_spatial X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_split_while_entail_wit_6_2_split_goal_spatial X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_split_while_entail_wit_6_2_split_goal_spatial X x l l1 l2 l_new x_data p_head PreH1 PreH2 PreH3 PreH4
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_while_return_wit_1 : SimpleC.EE.QCP_demos_LLM.sll_split_while_goal.split_while_return_wit_1 := by
  right
  intro X x l l1 l2 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_split_while_return_wit_1_split_goal_1 X x l l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_split_while_return_wit_1_split_goal_1 X x l l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_split_while_return_wit_1_split_goal_1 X x l l1 l2 PreH1 PreH2
    | exact proof_of_split_while_return_wit_1_split_goal_spatial X x l l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_split_while_return_wit_1_split_goal_spatial X x l l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_split_while_return_wit_1_split_goal_spatial X x l l1 l2 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

end SimpleC.EE.QCP_demos_LLM.sll_split_while_proof_manual
