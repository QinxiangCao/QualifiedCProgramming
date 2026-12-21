import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_glibc_slist_clean_multi_append_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal.glibc_slist_clean_multi_append_entail_wit_1 := by
  left
  pre_process

theorem proof_of_glibc_slist_clean_multi_append_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal.glibc_slist_clean_multi_append_entail_wit_2 := by
  left
  pre_process
  unfold residual_prog_in_glibc_slist_clean_multi_append_M_call_1 at PreH1
  err_prog_nf in PreH1
  Exists l3_2
  entailer!
  unfold residual_prog_in_glibc_slist_clean_multi_append_M_call_2
  err_prog_nf
  exact PreH1

theorem proof_of_glibc_slist_clean_multi_append_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal.glibc_slist_clean_multi_append_return_wit_1 := by
  left
  pre_process
  unfold residual_prog_in_glibc_slist_clean_multi_append_M_call_2 at PreH1
  err_prog_nf in PreH1
  Exists l3
  entailer!

theorem proof_of_glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal.glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := fun r _ => r = (l1 ++ l2) ++ l3
  have hs : safeExec ATrue (glibc_slist_clean_multi_append_M l1 l2 l3) X := by
    have ht := glibc_slist_clean_multi_append_M_Hoare l1 l2 l3
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1 l2 l3
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l4
  pureIntros
  have he : l4 = (l1 ++ l2) ++ l3 := by
    have hr : safeExec ATrue (MonadErr.ret l4) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 l4 s ⟨rfl,rfl⟩
  subst l4
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_proof_manual
