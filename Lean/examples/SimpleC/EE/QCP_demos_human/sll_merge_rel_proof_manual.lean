import SimpleC.EE.QCP_demos_human.sll_merge_rel_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.sll_merge_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

open MonadLib MonadLib.StateRelMonad MonadLib.Examples.mergesort
open scoped MonadNotation StateRelMonadNotation


theorem proof_of_merge_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_split_rec_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  pureIntros
  subst l
  unfold split_rec_rel at PreH2
  rw [StateRelMonad.program_eq_of_equiv (split_rec_rel_unfold ([], l1, l2))] at PreH2
  simp only [split_rec_rel_f] at PreH2
  state_prog_nf in PreH2
  entailer_with (exact PreH2)

theorem proof_of_split_rec_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  entailer!

theorem proof_of_split_rec_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)

theorem proof_of_merge_sort_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero q_v s2 PreH1)
  pureIntros
  subst s2
  entailer_with (exact PreH2)

theorem proof_of_merge_sort_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero q_v s2 PreH1)
  entailer!

theorem proof_of_merge_sort3_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)

theorem proof_of_merge_sort3_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_entail_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort3_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [StateRelMonad.program_eq_of_equiv (gmergesortrec_unfold l)] at PreH6
  simp only [gmergesortrec_f] at PreH6
  state_safe_choice_l PreH6
  apply highstependret_derive (ext_sort l) MonadLib.StateRelMonad.ATrue l0 (fun _ => MonadLib.StateRelMonad.ATrue)
  · apply hseval_stateless_ret
    exact ⟨PreH1, PreH2⟩
  · exact PreH6

theorem proof_of_merge_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_entail_wit_1 := by
  right
  intro s1 s2 X PreH1 state hs
  repeat' first
    | exact proof_of_merge_entail_wit_1_split_goal_1 s1 s2 X PreH1 state hs
    | exact (proof_of_merge_entail_wit_1_split_goal_1 s1 s2 X PreH1 state hs).2
    | exact proof_of_merge_entail_wit_1_split_goal_1 s1 s2 X PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_rec_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_return_wit_1 := by
  right
  intro l l1 l2 X x PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_split_rec_return_wit_1_split_goal_spatial l l1 l2 X x PreH1 PreH2 state hs
    | exact (proof_of_split_rec_return_wit_1_split_goal_spatial l l1 l2 X x PreH1 PreH2 state hs).2
    | exact proof_of_split_rec_return_wit_1_split_goal_spatial l l1 l2 X x PreH1 PreH2
    | exact proof_of_split_rec_return_wit_1_split_goal_1 l l1 l2 X x PreH1 PreH2 state hs
    | exact (proof_of_split_rec_return_wit_1_split_goal_1 l l1 l2 X x PreH1 PreH2 state hs).2
    | exact proof_of_split_rec_return_wit_1_split_goal_1 l l1 l2 X x PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_rec_return_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_return_wit_2 := by
  right
  intro l X x l_new x_data s1 s2 PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_split_rec_return_wit_2_split_goal_1 l X x l_new x_data s1 s2 PreH1 PreH2 PreH3 state hs
    | exact (proof_of_split_rec_return_wit_2_split_goal_1 l X x l_new x_data s1 s2 PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_split_rec_return_wit_2_split_goal_1 l X x l_new x_data s1 s2 PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort_entail_wit_3 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_entail_wit_3 := by
  right
  pre_process
  all_goals entailer!
  all_goals exact PreH1

theorem proof_of_merge_sort_entail_wit_4 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_entail_wit_4 := by
  right
  pre_process
  all_goals entailer!
  all_goals exact PreH1

theorem proof_of_merge_sort_return_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_return_wit_2 := by
  right
  intro X s1 s2 q_v PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_merge_sort_return_wit_2_split_goal_1 X s1 s2 q_v PreH1 PreH2 state hs
    | exact (proof_of_merge_sort_return_wit_2_split_goal_1 X s1 s2 q_v PreH1 PreH2 state hs).2
    | exact proof_of_merge_sort_return_wit_2_split_goal_1 X s1 s2 q_v PreH1 PreH2
    | exact proof_of_merge_sort_return_wit_2_split_goal_spatial X s1 s2 q_v PreH1 PreH2 state hs
    | exact (proof_of_merge_sort_return_wit_2_split_goal_spatial X s1 s2 q_v PreH1 PreH2 state hs).2
    | exact proof_of_merge_sort_return_wit_2_split_goal_spatial X s1 s2 q_v PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor


theorem proof_of_merge_sort3_entail_wit_3 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_entail_wit_3 := by
  right
  pre_process
  all_goals entailer!
  all_goals exact PreH1

theorem proof_of_merge_sort3_entail_wit_4 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_entail_wit_4 := by
  right
  pre_process
  all_goals entailer!
  all_goals exact PreH1

theorem proof_of_merge_sort3_return_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_return_wit_2 := by
  right
  intro l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  repeat' first
    | exact proof_of_merge_sort3_return_wit_2_split_goal_1 l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
    | exact (proof_of_merge_sort3_return_wit_2_split_goal_1 l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs).2
    | exact proof_of_merge_sort3_return_wit_2_split_goal_1 l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    | exact hs
    | exact hs.2
    | constructor


theorem proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (gmergesortrec l) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l X'
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  Exists result
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue result (by assumption))

theorem proof_of_merge_sort3_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := gmergesortrec l ()
  have hsafe : safeExec MonadLib.StateRelMonad.ATrue (gmergesortrec l) X := ⟨(), trivial, fun _ _ h => h⟩
  Exists l X
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  have hr : safeExec MonadLib.StateRelMonad.ATrue (StateRelMonad.ret result) X := by assumption
  rcases StateRelMonad.safeExec_ret result MonadLib.StateRelMonad.ATrue X hr with ⟨s, _, hrun⟩
  have hc := functional_correctness_gmergesort l () result s trivial hrun
  Exists result
  entailer!

theorem proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort2_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (gmergesortrec l) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l X'
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  Exists result
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue result (by assumption))

theorem proof_of_merge_sort2_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort2_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := gmergesortrec l ()
  have hsafe : safeExec MonadLib.StateRelMonad.ATrue (gmergesortrec l) X := ⟨(), trivial, fun _ _ h => h⟩
  Exists l X
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  have hr : safeExec MonadLib.StateRelMonad.ATrue (StateRelMonad.ret result) X := by assumption
  rcases StateRelMonad.safeExec_ret result MonadLib.StateRelMonad.ATrue X hr with ⟨s, _, hrun⟩
  have hc := functional_correctness_gmergesort l () result s trivial hrun
  Exists result
  entailer!

theorem proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (mergesortrec l) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l X'
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  Exists result
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue result (by assumption))

theorem proof_of_merge_sort_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := mergesortrec l ()
  have hsafe : safeExec MonadLib.StateRelMonad.ATrue (mergesortrec l) X := ⟨(), trivial, fun _ _ h => h⟩
  Exists l X
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  have hr : safeExec MonadLib.StateRelMonad.ATrue (StateRelMonad.ret result) X := by assumption
  rcases StateRelMonad.safeExec_ret result MonadLib.StateRelMonad.ATrue X hr with ⟨s, _, hrun⟩
  have hc := functional_correctness_mergesort l () result s trivial hrun
  Exists result
  entailer!

theorem proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  Intros pv qv
  pureIntros
  rcases StateRelMonad.safeExec_bind (split_rec_rel l l1 l2) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsplit, hcontinue⟩
  Exists l l1 l2 X' pv qv
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros s1 s2 p1 p2
  Exists s1 s2 p1 p2
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue (maketuple s1 s2) (by assumption))

theorem proof_of_split_rec_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_low_level_spec_entail_high_level_spec := by
  pre_process
  Intros pv qv
  pureIntros
  Exists l ([] : List Int) ([] : List Int) X pv qv
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros s1 s2 p1 p2
  Exists s1 s2 p1 p2
  entailer!

theorem proof_of_merge_entail_wit_2_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_entail_wit_2_1 := by
  left
  pre_process
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllbseg_len1 t x x_data PreH5)
  sep_apply (sllbseg_sllbseg &("ret") t (next_addr x) l3 [x_data])
  sep_apply (store_ptr_undef_store_ptr naive_C_Rules (next_addr x) x_next)
  Exists l1_new (y_data :: l2_new) (l3 ++ [x_data])
  simp only [sll]
  Exists y_next
  entailer!
  subst l1 l2
  unfold merge_from_mid_rel at PreH6 ⊢
  rw [StateRelMonad.program_eq_of_equiv (repeat_break_unfold merge_body (x_data :: l1_new, y_data :: l2_new, l3))] at PreH6
  dsimp only at PreH6
  state_prove_by_one_abs_step (.by_continue (l1_new, (y_data :: l2_new), l3 ++ [x_data]))
  simp only [merge_body]
  state_abs_choice_left
  state_abs_test_step
  · omega
  · state_abs_ret_step

theorem proof_of_merge_entail_wit_2_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_entail_wit_2_2 := by
  left
  pre_process
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllbseg_len1 t y y_data PreH4)
  sep_apply (sllbseg_sllbseg &("ret") t (next_addr y) l3 [y_data])
  sep_apply (store_ptr_undef_store_ptr naive_C_Rules (next_addr y) y_next)
  Exists (x_data :: l1_new) l2_new (l3 ++ [y_data])
  simp only [sll]
  Exists x_next
  entailer!
  subst l1 l2
  unfold merge_from_mid_rel at PreH6 ⊢
  rw [StateRelMonad.program_eq_of_equiv (repeat_break_unfold merge_body (x_data :: l1_new, y_data :: l2_new, l3))] at PreH6
  dsimp only at PreH6
  state_prove_by_one_abs_step (.by_continue ((x_data :: l1_new), l2_new, l3 ++ [y_data]))
  simp only [merge_body]
  state_abs_choice_right
  state_abs_test_step
  · omega
  · state_abs_ret_step

theorem proof_of_merge_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_return_wit_1 := by
  pre_process
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH1)
  Intros
  subst_vars
  sep_apply sllseg_sll
  Exists (l3 ++ l2)
  entailer!
  unfold merge_from_mid_rel at PreH2
  rw [StateRelMonad.program_eq_of_equiv
    (repeat_break_unfold merge_body ([], l2, l3))] at PreH2
  dsimp only at PreH2
  state_prove_by_one_abs_step (.by_break (l3 ++ l2))
  simp only [merge_body]
  state_abs_ret_step

theorem proof_of_merge_return_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_return_wit_2 := by
  pre_process
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero y l2 PreH1)
  Intros
  subst_vars
  sep_apply sllseg_sll
  Exists (l3 ++ l1)
  entailer!
  unfold merge_from_mid_rel at PreH3
  rw [StateRelMonad.program_eq_of_equiv
    (repeat_break_unfold merge_body (l1, [], l3))] at PreH3
  dsimp only at PreH3
  state_prove_by_one_abs_step (.by_break (l3 ++ l1))
  cases l1 <;> simp only [merge_body] <;> state_abs_ret_step

theorem proof_of_merge_which_implies_wit_3 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_which_implies_wit_3 := by
  pre_process
  sep_apply sllbseg_2_sllseg
  Intros ret'
  Exists ret'
  entailer!

theorem proof_of_split_rec_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_which_implies_wit_2 := by
  pre_process
  subst l
  entailer!
  simp only [sll]
  entailer!
  Exists p_v_next
  entailer!
  unfold split_rec_rel at PreH1
  exact split_rel_eval_xnotnil x_data l_new l1
    l2 MonadLib.StateRelMonad.ATrue X PreH1

theorem proof_of_merge_sort_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_entail_wit_1 := by
  pre_process
  simp only [sll]
  entailer!
  unfold mergesortrec_loc0
  rw [StateRelMonad.program_eq_of_equiv
    (mergesortrec_unfold l)] at PreH1
  simp only [mergesortrec_f] at PreH1
  exact PreH1

theorem proof_of_merge_sort_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (sll_not_zero' q_v s2 PreH1)
  Exists s1 s2
  entailer!
  cases s2 with
  | nil => contradiction
  | cons a tail =>
    simpa only [applyf, maketuple, mergesortrec_loc0, mergesortrec_loc1] using PreH2

theorem proof_of_merge_sort_partial_solve_wit_3_pure : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_3_pure := by
  pre_process

theorem proof_of_merge_sort3_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_entail_wit_1 := by
  pre_process
  simp only [sll]
  entailer!
  unfold gmergesortrec_loc0
  rw [StateRelMonad.program_eq_of_equiv
    (gmergesortrec_unfold l)] at PreH4
  simp only [gmergesortrec_f] at PreH4
  have hlong : 2 <= Zlength l := by omega
  state_safe_choice_r PreH4 <;> try exact hlong
  rel_rw [split_rel_refine_ext_split l]
  exact PreH4

theorem proof_of_merge_sort3_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_entail_wit_2 := by
  pre_process
  Exists s1 s2
  entailer!

theorem proof_of_merge_sort3_partial_solve_wit_5_pure : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_5_pure := by
  pre_process

end SimpleC.EE.QCP_demos_human.sll_merge_rel_proof_manual
