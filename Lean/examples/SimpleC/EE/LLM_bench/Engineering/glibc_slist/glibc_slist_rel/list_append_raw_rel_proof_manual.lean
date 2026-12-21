import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_list_append_raw_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_goal.list_append_raw_entail_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (sll_not_zero' x l1 PreH1)
  Intros_p hn
  entailer!
  cases l1 with
  | nil => exact False.elim (hn rfl)
  | cons a rest =>
    unfold list_append_raw_M list_append_raw_M_before at PreH2
    err_prog_nf in PreH2
    exact PreH2

theorem proof_of_list_append_raw_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_goal.list_append_raw_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold residual_prog_in_list_append_raw_M_call_1 at PreH1
  err_prog_nf in PreH1
  Exists (l2_2 ++ v :: l2)
  entailer!
  sep_apply_right (sllseg_sll x retval l2_2 (v::l2))
  rw [sll.eq_2]
  Exists y
  entailer!

theorem proof_of_list_append_raw_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_goal.list_append_raw_return_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH1)
  Intros_p he
  subst l1
  unfold list_append_raw_M list_append_raw_M_before at PreH2
  err_prog_nf in PreH2
  Exists l2
  entailer!

theorem proof_of_list_append_raw_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_goal.list_append_raw_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := fun r _ => r = l1 ++ l2
  have hs : safeExec ATrue (list_append_raw_M l1 l2) X := by
    have ht := list_append_raw_M_Hoare l1 l2
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1 l2
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l3
  pureIntros
  have he : l3 = l1 ++ l2 := by
    have hr : safeExec ATrue (MonadErr.ret l3) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 l3 s ⟨rfl,rfl⟩
  subst l3
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_proof_manual
