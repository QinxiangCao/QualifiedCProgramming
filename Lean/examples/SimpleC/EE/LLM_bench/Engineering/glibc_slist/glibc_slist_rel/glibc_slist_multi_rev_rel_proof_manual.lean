import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_rev_append_local_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.rev_append_local_entail_wit_1 := by
  left
  pre_process
  unfold rev_append_local_M rev_append_local_M_loop_before at PreH1
  err_prog_nf in PreH1
  Exists l1 l2
  entailer!

theorem proof_of_rev_append_local_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.rev_append_local_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l1
  have hg : rev_append_local_guardP (x::l0,l2) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.bind (rev_append_local_M_loop l0 (x::l2)) rev_append_local_M_loop_end) X := by
    unfold rev_append_local_M_loop rev_append_local_M_loop_aux at PreH3
    err_unfold_loop in PreH3
    unfold rev_append_local_M_loop_body at PreH3
    err_prog_nf in PreH3
    err_safe_choice_r PreH3
    unfold rev_append_local_M_loop_M2 MonadLib.«continue» at PreH3
    err_prog_nf in PreH3
    exact PreH3
  Exists l0 (x::l2)
  rw [sll.eq_2]
  Exists dst
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 src

theorem proof_of_rev_append_local_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.rev_append_local_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero src l1 PreH1)
  Intros_p he
  subst l1
  have hg : ¬rev_append_local_guardP ([],l2) := fun h => h rfl
  have hs : safeExec ATrue (MonadErr.ret l2) X := by
    unfold rev_append_local_M_loop rev_append_local_M_loop_aux at PreH2
    err_unfold_loop in PreH2
    unfold rev_append_local_M_loop_body at PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2
    unfold rev_append_local_M_loop_M1 MonadLib.«break» rev_append_local_M_loop_end at PreH2
    err_prog_nf in PreH2
    exact PreH2
  Exists l2
  entailer!

theorem proof_of_glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := fun r _ => r = l2.reverse ++ l1.reverse
  have hs : safeExec ATrue (glibc_slist_clean_multi_rev_M l1 l2) X := by
    have ht := glibc_slist_clean_multi_rev_M_Hoare l1 l2
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1 l2
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l3
  pureIntros
  have he : l3 = l2.reverse ++ l1.reverse := by
    have hr : safeExec ATrue (MonadErr.ret l3) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 l3 s ⟨rfl,rfl⟩
  subst l3
  entailer!
theorem proof_of_glibc_slist_clean_multi_rev_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.glibc_slist_clean_multi_rev_entail_wit_1 := by
  left
  pre_process
  unfold glibc_slist_clean_multi_rev_M at PreH1
  err_prog_nf in PreH1
  simp only [sll.eq_1]
  entailer!
  apply safeExec_proequiv _ _ _ _ ?_ PreH1
  apply bind_equiv
  · exact ⟨fun _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  · intro r
    exact bind_ret_r (rev_append_local_M l2 r)

theorem proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.glibc_slist_clean_multi_rev_partial_solve_wit_2_pure := by
  left
  pre_process
  err_prog_nf in PreH1
  entailer!

theorem proof_of_rev_append_local_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_goal.rev_append_local_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  have hh : safeExec ATrue (MonadErr.bind (rev_append_local_M l1 l2) cont) X := by assumption
  rcases safeExec_bind (rev_append_local_M l1 l2) cont ATrue X hh with ⟨Y,hy,hcont⟩
  Exists Y l1 l2
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l3_2
  pureIntros
  have hr : safeExec ATrue (MonadErr.ret l3_2) Y := by assumption
  have hs := hcont ATrue l3_2 hr
  Exists l3_2
  entailer!
  err_prog_nf
  exact hs
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_proof_manual
