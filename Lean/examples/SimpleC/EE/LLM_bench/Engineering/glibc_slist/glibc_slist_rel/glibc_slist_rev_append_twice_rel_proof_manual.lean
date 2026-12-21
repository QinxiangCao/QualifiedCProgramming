import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_glibc_slist_clean_rev_append_twice_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_goal.glibc_slist_clean_rev_append_twice_entail_wit_1 := by
  left
  pre_process
  unfold glibc_slist_clean_rev_append_twice_M glibc_slist_clean_rev_append_twice_M_loop_before at PreH1
  err_prog_nf in PreH1
  Exists l1 l2
  entailer!

theorem proof_of_glibc_slist_clean_rev_append_twice_entail_wit_2_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_goal.glibc_slist_clean_rev_append_twice_entail_wit_2_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l1 l0
  have hg : glibc_slist_clean_rev_append_twice_guardP (x_2::x_3::l0_2,l2) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_rev_append_twice_M_loop l0_2 (x_3::x_2::l2)) glibc_slist_clean_rev_append_twice_M_loop_end) X := by
    unfold glibc_slist_clean_rev_append_twice_M_loop glibc_slist_clean_rev_append_twice_M_loop_aux at PreH5
    err_unfold_loop in PreH5
    unfold glibc_slist_clean_rev_append_twice_M_loop_body at PreH5
    err_prog_nf in PreH5
    err_safe_choice_r PreH5
    unfold glibc_slist_clean_rev_append_twice_M_loop_M2 MonadLib.«continue» at PreH5
    err_prog_nf in PreH5
    exact PreH5
  Exists l0_2 (x_3::x_2::l2)
  rw [sll.eq_2]
  Exists x
  rw [sll.eq_2]
  Exists y
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y_3

theorem proof_of_glibc_slist_clean_rev_append_twice_entail_wit_2_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_goal.glibc_slist_clean_rev_append_twice_entail_wit_2_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero y_2 l0 PreH1)
  Intros_p he
  subst l0 l1
  have hg : glibc_slist_clean_rev_append_twice_guardP ([x_2],l2) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_rev_append_twice_M_loop [] (x_2::l2)) glibc_slist_clean_rev_append_twice_M_loop_end) X := by
    unfold glibc_slist_clean_rev_append_twice_M_loop glibc_slist_clean_rev_append_twice_M_loop_aux at PreH4
    err_unfold_loop in PreH4
    unfold glibc_slist_clean_rev_append_twice_M_loop_body at PreH4
    err_prog_nf in PreH4
    err_safe_choice_r PreH4
    unfold glibc_slist_clean_rev_append_twice_M_loop_M2 MonadLib.«continue» at PreH4
    err_prog_nf in PreH4
    exact PreH4
  Exists ([] : List Int) (x_2::l2)
  simp only [sll.eq_1]
  rw [sll.eq_2]
  Exists y
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y_2

theorem proof_of_glibc_slist_clean_rev_append_twice_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_goal.glibc_slist_clean_rev_append_twice_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH1)
  Intros_p he
  subst l1
  have hg : ¬glibc_slist_clean_rev_append_twice_guardP ([],l2) := fun h => h rfl
  have hs : safeExec ATrue (MonadErr.ret l2) X := by
    unfold glibc_slist_clean_rev_append_twice_M_loop glibc_slist_clean_rev_append_twice_M_loop_aux at PreH2
    err_unfold_loop in PreH2
    unfold glibc_slist_clean_rev_append_twice_M_loop_body at PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2
    unfold glibc_slist_clean_rev_append_twice_M_loop_M1 MonadLib.«break» glibc_slist_clean_rev_append_twice_M_loop_end at PreH2
    err_prog_nf in PreH2
    exact PreH2
  Exists l2
  entailer!

theorem proof_of_glibc_slist_clean_rev_append_twice_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_goal.glibc_slist_clean_rev_append_twice_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := fun r _ => r = l1.reverse ++ l2
  have hs : safeExec ATrue (glibc_slist_clean_rev_append_twice_M l1 l2) X := by
    have ht := glibc_slist_clean_rev_append_twice_M_Hoare l1 l2
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1 l2
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l3
  pureIntros
  have he : l3 = l1.reverse ++ l2 := by
    have hr : safeExec ATrue (MonadErr.ret l3) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 l3 s ⟨rfl,rfl⟩
  subst l3
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_proof_manual
