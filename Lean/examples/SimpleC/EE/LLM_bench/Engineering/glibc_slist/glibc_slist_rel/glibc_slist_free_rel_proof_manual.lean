import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_glibc_slist_clean_free_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_goal.glibc_slist_clean_free_entail_wit_1 := by
  left
  pre_process
  unfold glibc_slist_clean_free_M glibc_slist_clean_free_M_loop_before at PreH1
  err_prog_nf in PreH1
  Exists l1
  entailer!

theorem proof_of_glibc_slist_clean_free_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_goal.glibc_slist_clean_free_entail_wit_2 := by
  left
  pre_process
  subst l1
  have hg : glibc_slist_clean_free_guardP (x_2::l0) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_free_M_loop l0) glibc_slist_clean_free_M_loop_end) X := by
    unfold glibc_slist_clean_free_M_loop glibc_slist_clean_free_M_loop_aux at PreH3
    err_unfold_loop in PreH3
    unfold glibc_slist_clean_free_M_loop_body at PreH3
    err_prog_nf in PreH3
    err_safe_choice_r PreH3
    unfold glibc_slist_clean_free_M_loop_M2 MonadLib.«continue» at PreH3
    err_prog_nf in PreH3
    exact PreH3
  Exists l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y

theorem proof_of_glibc_slist_clean_free_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_goal.glibc_slist_clean_free_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH1)
  Intros_p he
  subst l1
  entailer!
  have hg : ¬glibc_slist_clean_free_guardP [] := fun h => h rfl
  unfold glibc_slist_clean_free_M_loop glibc_slist_clean_free_M_loop_aux at PreH2
  err_unfold_loop in PreH2
  unfold glibc_slist_clean_free_M_loop_body at PreH2
  err_prog_nf in PreH2
  err_safe_choice_l PreH2
  unfold glibc_slist_clean_free_M_loop_M1 glibc_slist_clean_free_M_loop_end MonadLib.«break» at PreH2
  err_prog_nf in PreH2
  exact PreH2

theorem proof_of_glibc_slist_clean_free_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_goal.glibc_slist_clean_free_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : Unit → Unit → Prop := fun _ _ => True
  have hs : safeExec ATrue (glibc_slist_clean_free_M l1) X := by
    have ht := glibc_slist_clean_free_M_Hoare l1
    exact ⟨(),trivial,ht.2 () trivial,fun _ _ _ => trivial⟩
  Exists X l1
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  entailer!

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_proof_manual
