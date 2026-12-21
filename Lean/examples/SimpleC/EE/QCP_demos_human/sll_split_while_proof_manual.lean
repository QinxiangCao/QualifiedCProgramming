import SimpleC.EE.QCP_demos_human.sll_split_while_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.sll_split_while_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

open MonadLib MonadLib.StateRelMonad MonadLib.Examples.mergesort


theorem proof_of_split_while_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  pureIntros
  subst l
  entailer!
  apply highstependret_derive (P' := fun _ => MonadLib.StateRelMonad.ATrue)
  · exact split_rec_rel_eval_xnil l1 l2 MonadLib.StateRelMonad.ATrue
  · exact PreH2

theorem proof_of_split_while_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  entailer!

theorem proof_of_split_while_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_return_wit_1 := by
  right
  intro X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4 state hs
  repeat' first
    | exact proof_of_split_while_return_wit_1_split_goal_spatial X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_split_while_return_wit_1_split_goal_spatial X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_split_while_return_wit_1_split_goal_spatial X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4
    | exact proof_of_split_while_return_wit_1_split_goal_1 X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_split_while_return_wit_1_split_goal_1 X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_split_while_return_wit_1_split_goal_1 X l l1 l2 x p_v_2 q_v_2 PreH1 PreH2 PreH3 PreH4
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_while_entail_wit_2_2 : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_entail_wit_2_2 := by
  right
  pre_process
  letI : CEnv := sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x_next l1_new PreH1)
  pureIntros
  subst l1_new
  entailer!
  unfold split_rec_rel at PreH2 ⊢
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (([] : List Int), l2, x_data :: l1))] at PreH2
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (([] : List Int), x_data :: l1, l2))]
  simp only [split_rec_rel_f] at PreH2 ⊢
  state_prog_nf in PreH2
  exact PreH2

theorem proof_of_split_while_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_which_implies_wit_2 := by
  pre_process
  letI : CEnv := sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  entailer!
  · sep_apply (sllseg_len1 p_v x_data p_v_next PreH3)
    sep_apply sllseg_sll
    simp only [List.cons_append]
    exact SacContext.rules.toContext.derivable1_refl _
  · subst l
    exact split_rel_eval_xnotnil x_data l_new l1 l2 MonadLib.StateRelMonad.ATrue
      X PreH1

theorem proof_of_split_while_which_implies_wit_4 : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_which_implies_wit_4 := by
  pre_process
  letI : CEnv := sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  entailer!
  · sep_apply (sllseg_len1 q_v x_data2 q_v_next PreH3)
    sep_apply sllseg_sll
    simp only [List.cons_append]
    exact SacContext.rules.toContext.derivable1_refl _
  · subst l
    unfold split_rec_rel at PreH1
    rw [StateRelMonad.program_eq_of_equiv
      (split_rec_rel_unfold (x_data2 :: l_new, l2, x_data :: l1))] at PreH1
    simp only [split_rec_rel_f] at PreH1
    change safeExec MonadLib.StateRelMonad.ATrue
      (StateRelMonad.bind
        (StateRelMonad.bind
          (split_rec_rel' (l_new, x_data :: l1, x_data2 :: l2)) reversepair)
        reversepair) X at PreH1
    state_prog_nf in PreH1
    have hreverse :
        (fun p : List Int × List Int =>
          StateRelMonad.bind (reversepair p) reversepair) =
        (fun p => StateRelMonad.ret p) := by
      funext pair
      exact StateRelMonad.program_eq_of_equiv
        (bind_2_reversepair_equiv_Id pair)
    rw [hreverse] at PreH1
    state_prog_nf in PreH1
    exact PreH1

end SimpleC.EE.QCP_demos_human.sll_split_while_proof_manual
