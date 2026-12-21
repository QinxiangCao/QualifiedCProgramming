import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.sll_merge_rel_proof_manual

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

theorem proof_of_merge_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_split_rec_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst l
  exact split_rel_eval_xnotnil x_data l_new l1 l2 MonadLib.StateRelMonad.ATrue X PreH2

theorem proof_of_split_rec_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  pureIntros
  subst l
  unfold split_rec_rel at PreH2
  rw [StateRelMonad.program_eq_of_equiv (split_rec_rel_unfold ([], l1, l2))] at PreH2
  simp only [split_rec_rel_f] at PreH2
  state_prog_nf in PreH2
  entailer_with (exact PreH2)

theorem proof_of_split_rec_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l PreH1)
  entailer!

theorem proof_of_split_rec_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [StateRelMonad.program_eq_of_equiv (mergesortrec_unfold l)] at PreH5
  exact PreH5

theorem proof_of_merge_sort_entail_wit_5_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_5_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort_entail_wit_6_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_6_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero qv' s2 PreH1)
  pureIntros
  subst s2
  entailer_with (exact PreH2)

theorem proof_of_merge_sort_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero qv' s2 PreH1)
  entailer!

theorem proof_of_merge_sort_partial_solve_wit_1_pure_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_partial_solve_wit_1_pure_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort3_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [StateRelMonad.program_eq_of_equiv (gmergesortrec_unfold l)] at PreH7
  simp only [gmergesortrec_f] at PreH7
  have hlong : 2 <= Zlength l := by omega
  state_safe_choice_r PreH7 <;> try exact hlong
  rel_rw [split_rel_refine_ext_split l]
  exact PreH7

theorem proof_of_merge_sort3_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort3_entail_wit_5_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_5_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort3_entail_wit_6_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_6_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_sort3_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [StateRelMonad.program_eq_of_equiv (gmergesortrec_unfold l)] at PreH6
  simp only [gmergesortrec_f] at PreH6
  state_safe_choice_l PreH6
  apply highstependret_derive (ext_sort l) MonadLib.StateRelMonad.ATrue l0 (fun _ => MonadLib.StateRelMonad.ATrue)
  · apply hseval_stateless_ret
    exact ⟨PreH1, PreH2⟩
  · exact PreH6

theorem proof_of_merge_sort3_partial_solve_wit_3_pure_split_goal_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_partial_solve_wit_3_pure_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals first | assumption | rfl

theorem proof_of_merge_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_entail_wit_1 := by
  right
  intro s1 s2 X PreH1 state hs
  repeat' first
    | exact proof_of_merge_entail_wit_1_split_goal_1 s1 s2 X PreH1 state hs
    | exact (proof_of_merge_entail_wit_1_split_goal_1 s1 s2 X PreH1 state hs).2
    | exact proof_of_merge_entail_wit_1_split_goal_1 s1 s2 X PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_entail_wit_3_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_entail_wit_3_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sllbseg_len1 t x xdata PreH3)
  sep_apply (sllbseg_sllbseg &("ret") t (next_addr x) l3 [xdata])
  sep_apply (store_ptr_undef_store_ptr naive_C_Rules (next_addr x) xnext)
  Exists l1_new (ydata :: l2_new) (l3 ++ [xdata])
  simp only [sll]
  Exists ynext
  entailer!
  subst l1 l2
  unfold merge_from_mid_rel at PreH2 ⊢
  rw [StateRelMonad.program_eq_of_equiv (repeat_break_unfold merge_body (xdata :: l1_new, ydata :: l2_new, l3))] at PreH2
  dsimp only at PreH2
  state_prove_by_one_abs_step (.by_continue (l1_new, (ydata :: l2_new), l3 ++ [xdata]))
  simp only [merge_body]
  state_abs_choice_left
  state_abs_test_step
  · omega
  · state_abs_ret_step

theorem proof_of_merge_entail_wit_3_2 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_entail_wit_3_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sllbseg_len1 t y ydata PreH4)
  sep_apply (sllbseg_sllbseg &("ret") t (next_addr y) l3 [ydata])
  sep_apply (store_ptr_undef_store_ptr naive_C_Rules (next_addr y) ynext)
  Exists (xdata :: l1_new) l2_new (l3 ++ [ydata])
  simp only [sll]
  Exists xnext
  entailer!
  subst l1 l2
  unfold merge_from_mid_rel at PreH2 ⊢
  rw [StateRelMonad.program_eq_of_equiv (repeat_break_unfold merge_body (xdata :: l1_new, ydata :: l2_new, l3))] at PreH2
  dsimp only at PreH2
  state_prove_by_one_abs_step (.by_continue ((xdata :: l1_new), l2_new, l3 ++ [ydata]))
  simp only [merge_body]
  state_abs_choice_right
  state_abs_test_step
  · omega
  · state_abs_ret_step

theorem proof_of_merge_entail_wit_4_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_entail_wit_4_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sll_zero x l1 PreH1)
  pureIntros
  subst l1
  sep_apply (sllbseg_2_sllseg &("ret") t y l3)
  Intros root
  sep_apply (sllseg_sll root y l3 l2)
  Exists (l3 ++ l2) root
  entailer!
  unfold merge_from_mid_rel at PreH2
  rw [StateRelMonad.program_eq_of_equiv (repeat_break_unfold merge_body ([], l2, l3))] at PreH2
  skip
  all_goals simp only [merge_body] at PreH2
  all_goals state_prog_nf in PreH2
  all_goals exact PreH2

theorem proof_of_merge_entail_wit_4_2 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_entail_wit_4_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sll_zero y l2 PreH1)
  pureIntros
  subst l2
  sep_apply (sllbseg_2_sllseg &("ret") t x l3)
  Intros root
  sep_apply (sllseg_sll root x l3 l1)
  Exists (l3 ++ l1) root
  entailer!
  unfold merge_from_mid_rel at PreH3
  rw [StateRelMonad.program_eq_of_equiv (repeat_break_unfold merge_body (l1, [], l3))] at PreH3
  cases l1
  all_goals simp only [merge_body] at PreH3
  all_goals state_prog_nf in PreH3
  all_goals exact PreH3

theorem proof_of_split_rec_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_entail_wit_2 := by
  right
  intro l l1 l2 X x l_new x_data PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_split_rec_entail_wit_2_split_goal_1 l l1 l2 X x l_new x_data PreH1 PreH2 PreH3 state hs
    | exact (proof_of_split_rec_entail_wit_2_split_goal_1 l l1 l2 X x l_new x_data PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_split_rec_entail_wit_2_split_goal_1 l l1 l2 X x l_new x_data PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_rec_return_wit_1 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_return_wit_1 := by
  right
  intro l l1 l2 X x PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_split_rec_return_wit_1_split_goal_1 l l1 l2 X x PreH1 PreH2 state hs
    | exact (proof_of_split_rec_return_wit_1_split_goal_1 l l1 l2 X x PreH1 PreH2 state hs).2
    | exact proof_of_split_rec_return_wit_1_split_goal_1 l l1 l2 X x PreH1 PreH2
    | exact proof_of_split_rec_return_wit_1_split_goal_spatial l l1 l2 X x PreH1 PreH2 state hs
    | exact (proof_of_split_rec_return_wit_1_split_goal_spatial l l1 l2 X x PreH1 PreH2 state hs).2
    | exact proof_of_split_rec_return_wit_1_split_goal_spatial l l1 l2 X x PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_split_rec_return_wit_2 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_return_wit_2 := by
  right
  intro l X x l_2 s1 s2 x_data PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_split_rec_return_wit_2_split_goal_1 l X x l_2 s1 s2 x_data PreH1 PreH2 PreH3 state hs
    | exact (proof_of_split_rec_return_wit_2_split_goal_1 l X x l_2 s1 s2 x_data PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_split_rec_return_wit_2_split_goal_1 l X x l_2 s1 s2 x_data PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_3 := by
  right
  intro l X p q PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  repeat' first
    | exact proof_of_merge_sort_entail_wit_3_split_goal_1 l X p q PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_merge_sort_entail_wit_3_split_goal_1 l X p q PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_merge_sort_entail_wit_3_split_goal_1 l X p q PreH1 PreH2 PreH3 PreH4 PreH5
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  prop_apply (sll_not_zero' qv' s2 PreH1)
  Exists s1 s2
  entailer!
  cases s2 with
  | nil => contradiction
  | cons a tail =>
    simpa only [applyf, maketuple, mergesortrec_loc0, mergesortrec_loc1] using PreH2

theorem proof_of_merge_sort_entail_wit_5 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_5 := by
  right
  intro X q l0 l2 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_merge_sort_entail_wit_5_split_goal_1 X q l0 l2 PreH1 PreH2 state hs
    | exact (proof_of_merge_sort_entail_wit_5_split_goal_1 X q l0 l2 PreH1 PreH2 state hs).2
    | exact proof_of_merge_sort_entail_wit_5_split_goal_1 X q l0 l2 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort_entail_wit_6 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_entail_wit_6 := by
  right
  intro X q l0 l1 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_merge_sort_entail_wit_6_split_goal_1 X q l0 l1 PreH1 PreH2 state hs
    | exact (proof_of_merge_sort_entail_wit_6_split_goal_1 X q l0 l1 PreH1 PreH2 state hs).2
    | exact proof_of_merge_sort_entail_wit_6_split_goal_1 X q l0 l1 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort_return_wit_2 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_return_wit_2 := by
  right
  intro X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  repeat' first
    | exact proof_of_merge_sort_return_wit_2_split_goal_1 X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
    | exact (proof_of_merge_sort_return_wit_2_split_goal_1 X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs).2
    | exact proof_of_merge_sort_return_wit_2_split_goal_1 X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    | exact proof_of_merge_sort_return_wit_2_split_goal_spatial X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
    | exact (proof_of_merge_sort_return_wit_2_split_goal_spatial X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs).2
    | exact proof_of_merge_sort_return_wit_2_split_goal_spatial X p q s1 s2 qv' PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort_partial_solve_wit_1_pure : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_partial_solve_wit_1_pure := by
  right
  intro l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  repeat' first
    | exact proof_of_merge_sort_partial_solve_wit_1_pure_split_goal_1 l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_merge_sort_partial_solve_wit_1_pure_split_goal_1 l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_merge_sort_partial_solve_wit_1_pure_split_goal_1 l X x p q PreH1 PreH2 PreH3 PreH4 PreH5
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_3 := by
  right
  intro l X p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_merge_sort3_entail_wit_3_split_goal_1 l X p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_merge_sort3_entail_wit_3_split_goal_1 l X p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_merge_sort3_entail_wit_3_split_goal_1 l X p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_4 := by
  right
  intro l X p q s1 s2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_merge_sort3_entail_wit_4_split_goal_1 l X p q s1 s2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_merge_sort3_entail_wit_4_split_goal_1 l X p q s1 s2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_merge_sort3_entail_wit_4_split_goal_1 l X p q s1 s2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_entail_wit_5 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_5 := by
  right
  intro X l0 l2 PreH1 state hs
  repeat' first
    | exact proof_of_merge_sort3_entail_wit_5_split_goal_1 X l0 l2 PreH1 state hs
    | exact (proof_of_merge_sort3_entail_wit_5_split_goal_1 X l0 l2 PreH1 state hs).2
    | exact proof_of_merge_sort3_entail_wit_5_split_goal_1 X l0 l2 PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_entail_wit_6 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_entail_wit_6 := by
  right
  intro X l0 l1 PreH1 state hs
  repeat' first
    | exact proof_of_merge_sort3_entail_wit_6_split_goal_1 X l0 l1 PreH1 state hs
    | exact (proof_of_merge_sort3_entail_wit_6_split_goal_1 X l0 l1 PreH1 state hs).2
    | exact proof_of_merge_sort3_entail_wit_6_split_goal_1 X l0 l1 PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_return_wit_2 : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_return_wit_2 := by
  right
  intro l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  repeat' first
    | exact proof_of_merge_sort3_return_wit_2_split_goal_1 l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
    | exact (proof_of_merge_sort3_return_wit_2_split_goal_1 l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs).2
    | exact proof_of_merge_sort3_return_wit_2_split_goal_1 l X retval l0 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_partial_solve_wit_3_pure : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_partial_solve_wit_3_pure := by
  right
  intro l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_merge_sort3_partial_solve_wit_3_pure_split_goal_1 l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_merge_sort3_partial_solve_wit_3_pure_split_goal_1 l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_merge_sort3_partial_solve_wit_3_pure_split_goal_1 l X x p q PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (gmergesortrec l) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l X'
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  Exists result
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue result (by assumption))

theorem proof_of_merge_sort3_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort3_low_level_spec_entail_high_level_spec := by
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

theorem proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort2_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (gmergesortrec l) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l X'
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  Exists result
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue result (by assumption))

theorem proof_of_merge_sort2_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort2_low_level_spec_entail_high_level_spec := by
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

theorem proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (mergesortrec l) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsort, hcontinue⟩
  Exists l X'
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros result
  Exists result
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue result (by assumption))

theorem proof_of_merge_sort_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.merge_sort_low_level_spec_entail_high_level_spec := by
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

theorem proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  rcases StateRelMonad.safeExec_bind (split_rec_rel l l1 l2) c MonadLib.StateRelMonad.ATrue X (by assumption) with ⟨X', hsplit, hcontinue⟩
  Exists l l1 l2 X' pv qv
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros s1 s2 p1 p2
  Exists s1 s2 p1 p2
  entailer_with (exact hcontinue MonadLib.StateRelMonad.ATrue (maketuple s1 s2) (by assumption))

theorem proof_of_split_rec_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.sll_merge_rel_goal.split_rec_low_level_spec_entail_high_level_spec := by
  pre_process
  Exists l ([] : List Int) ([] : List Int) X pv qv
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros s1 s2 p1 p2
  Exists s1 s2 p1 p2
  entailer!

end SimpleC.EE.QCP_demos_LLM.sll_merge_rel_proof_manual
