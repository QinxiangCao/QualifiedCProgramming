import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal.glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec := by
  pre_process
  have hrange : range l1 := by assumption
  let X : (List Int × Int) → Unit → Prop := fun r _ => r = (l1,list_sum l1)
  have hs : safeExec ATrue (glibc_slist_clean_iter_back_M l1) X := by
    have ht := glibc_slist_clean_iter_back_M_Hoare l1
    exact ⟨(),trivial,ht.2 () hrange,fun r s hr => ht.1 r () s hrange hr⟩
  Exists X l1
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l2 r
  pureIntros
  have he : (l2,r) = (l1,list_sum l1) := by
    have hr : safeExec ATrue (MonadErr.ret (l2,r)) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 (l2,r) s ⟨rfl,rfl⟩
  cases he
  entailer!
theorem proof_of_glibc_slist_clean_iter_back_safety_wit_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal.glibc_slist_clean_iter_back_safety_wit_3 := by
  left
  pre_process
  unfold residual_prog_in_glibc_slist_clean_iter_back_M_call_1 at PreH1
  err_prog_nf in PreH1
  have hb := (safeExec_assert_seq _ _ _ _ PreH1).1
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal.glibc_slist_clean_iter_back_entail_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_not_zero x l1 PreH1)
  Intros x_next v ltail
  have he : l1 = v::ltail := by assumption
  subst l1
  have hr := (range_cons_inv v ltail PreH2).1
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_M ltail) (residual_prog_in_glibc_slist_clean_iter_back_M_call_1 v)) X := PreH3
  Exists v ltail x_next
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal.glibc_slist_clean_iter_back_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold residual_prog_in_glibc_slist_clean_iter_back_M_call_1 at PreH1
  err_prog_nf in PreH1
  have hs := (safeExec_assert_seq _ _ _ _ PreH1).2
  Exists (v::l2) (r+v)
  entailer!
  rw [sll.eq_2]
  Exists x_next
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal.glibc_slist_clean_iter_back_return_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH1)
  Intros_p he
  subst l1
  have hs : safeExec ATrue (MonadErr.ret (([] : List Int),(0 : Int))) X := PreH3
  Exists ([] : List Int) (0 : Int)
  simp only [sll.eq_1]
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_goal.glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  have hh : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_M l1) cont) X := by assumption
  rcases safeExec_bind (glibc_slist_clean_iter_back_M l1) cont ATrue X hh with ⟨Y,hy,hcont⟩
  Exists Y l1
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l2_2 r_2
  pureIntros
  have hr : safeExec ATrue (MonadErr.ret (l2_2,r_2)) Y := by assumption
  have hs := hcont ATrue (l2_2,r_2) hr
  Exists l2_2 r_2
  entailer!
  err_prog_nf
  exact hs
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_proof_manual
