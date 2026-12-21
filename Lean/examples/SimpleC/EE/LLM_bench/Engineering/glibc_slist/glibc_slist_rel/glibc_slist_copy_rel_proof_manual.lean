import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib (list_append_raw_M)

theorem proof_of_glibc_slist_clean_copy_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal.glibc_slist_clean_copy_entail_wit_1 := by
  left
  pre_process
  unfold glibc_slist_clean_copy_M glibc_slist_clean_copy_M_loop_before at PreH1
  err_prog_nf in PreH1
  Exists ([] : List Int) l1 ([] : List Int)
  simp only [sllseg, sll.eq_1]
  entailer!

theorem proof_of_glibc_slist_clean_copy_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal.glibc_slist_clean_copy_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst retval_next l2
  have hg : glibc_slist_clean_copy_guardP ((l1,x::l0),l3) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.bind (list_append_raw_M l3 [x]) (residual_prog_in_glibc_slist_clean_copy_M_call_1 l1 x l0)) X := by
    unfold glibc_slist_clean_copy_M_loop glibc_slist_clean_copy_M_loop_aux at PreH6
    err_unfold_loop in PreH6
    unfold glibc_slist_clean_copy_M_loop_body at PreH6
    err_prog_nf in PreH6
    err_safe_choice_r PreH6
    unfold glibc_slist_clean_copy_M_loop_M2 at PreH6
    err_prog_nf in PreH6
    err_safe_choice_r PreH6
    unfold residual_prog_in_glibc_slist_clean_copy_M_call_1
    unfold MonadLib.«continue» at PreH6 ⊢
    err_prog_nf in PreH6
    err_prog_nf
    exact PreH6
  Exists l1 l0 l3 x
  entailer!
  rw [sll.eq_2]
  Exists (0 : Int)
  simp only [sll.eq_1]
  entailer!

theorem proof_of_glibc_slist_clean_copy_entail_wit_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal.glibc_slist_clean_copy_entail_wit_3 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold residual_prog_in_glibc_slist_clean_copy_M_call_1 MonadLib.«continue» at PreH1
  err_prog_nf in PreH1
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_copy_M_loop (lprefix ++ [v]) lrest l3) glibc_slist_clean_copy_M_after_loop) X := PreH1
  sep_apply (sllseg_len1 node v y PreH2)
  sep_apply (sllseg_sllseg src node y lprefix [v])
  Exists (lprefix ++ [v]) lrest l3
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 retval

theorem proof_of_glibc_slist_clean_copy_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal.glibc_slist_clean_copy_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero node l2 PreH1)
  Intros_p he
  subst l2
  have hg : ¬glibc_slist_clean_copy_guardP ((l1,[]),l3) := fun h => h rfl
  have hs : safeExec ATrue (MonadErr.ret (l1,l3)) X := by
    unfold glibc_slist_clean_copy_M_loop glibc_slist_clean_copy_M_loop_aux at PreH2
    err_unfold_loop in PreH2
    unfold glibc_slist_clean_copy_M_loop_body at PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2
    unfold glibc_slist_clean_copy_M_loop_M1 MonadLib.«break» glibc_slist_clean_copy_M_after_loop glibc_slist_clean_copy_M_loop_end at PreH2
    err_prog_nf in PreH2
    simpa only [List.append_nil] using PreH2
  Exists l1 l3
  entailer!
  subst node
  have hm := sllseg_sll src 0 l1 []
  simp only [sll.eq_1, List.append_nil] at hm
  sep_apply_right hm
  entailer!

theorem proof_of_glibc_slist_clean_copy_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_goal.glibc_slist_clean_copy_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : (List Int × List Int) → Unit → Prop := fun r _ => r.1 = l1 ∧ glibc_slist_clean_copy_result l1 r.2
  have hs : safeExec ATrue (glibc_slist_clean_copy_M l1) X := by
    have ht := glibc_slist_clean_copy_M_Hoare l1
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l2_2 l3
  pureIntros
  have he : l2_2 = l1 ∧ glibc_slist_clean_copy_result l1 l3 := by
    have hr : safeExec ATrue (MonadErr.ret (l2_2,l3)) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 (l2_2,l3) s ⟨rfl,rfl⟩
  rcases he with ⟨he,hcopy⟩
  subst l2_2
  Exists l3
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_proof_manual
