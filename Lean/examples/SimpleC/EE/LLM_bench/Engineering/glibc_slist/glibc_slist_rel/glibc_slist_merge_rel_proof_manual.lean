import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_glibc_slist_clean_merge_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal.glibc_slist_clean_merge_entail_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (sll_not_zero' x l1 PreH1)
  Intros_p hn
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_merge_M_loop [] l1 l2) glibc_slist_clean_merge_M_after_loop) X := by
    cases l1 with
    | nil => exact False.elim (hn rfl)
    | cons v rest =>
      unfold glibc_slist_clean_merge_M glibc_slist_clean_merge_M_loop_before at PreH2
      err_prog_nf in PreH2
      exact PreH2
  Exists ([] : List Int) l1 l2
  simp only [sllseg]
  entailer!

theorem proof_of_glibc_slist_clean_merge_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal.glibc_slist_clean_merge_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  prop_apply (sll_not_zero' y_3 l0_2 PreH1)
  Intros_p hn
  have hg : glibc_slist_clean_merge_guardP ((l1,x_3::l0_2),x_2::l0) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_merge_M_loop (l1++[x_3,x_2]) l0_2 l0) glibc_slist_clean_merge_M_after_loop) X := by
    cases l0_2 with
    | nil => exact False.elim (hn rfl)
    | cons c rest =>
      unfold glibc_slist_clean_merge_M_loop glibc_slist_clean_merge_M_loop_aux at PreH5
      err_unfold_loop in PreH5
      unfold glibc_slist_clean_merge_M_loop_body at PreH5
      err_prog_nf in PreH5
      err_safe_choice_r PreH5
      unfold glibc_slist_clean_merge_M_loop_M2 MonadLib.«continue» at PreH5
      err_prog_nf in PreH5
      exact PreH5
  sep_apply (sllseg_len1 cursor x_3 y PreH6)
  sep_apply (sllseg_len1 y x_2 y_3 PreH4)
  have hm := sllseg_sllseg cursor y y_3 [x_3] [x_2]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg head cursor y_3 l1 [x_3,x_2])
  Exists (l1++[x_3,x_2]) l0_2 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y

theorem proof_of_glibc_slist_clean_merge_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal.glibc_slist_clean_merge_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero y l3 PreH1)
  Intros_p he
  subst l3
  have hg : ¬glibc_slist_clean_merge_guardP ((l1,l2),[]) := fun h => h rfl
  have hs : safeExec ATrue (MonadErr.ret (l1++l2)) X := by
    unfold glibc_slist_clean_merge_M_loop glibc_slist_clean_merge_M_loop_aux at PreH2
    err_unfold_loop in PreH2
    unfold glibc_slist_clean_merge_M_loop_body at PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2
    unfold glibc_slist_clean_merge_M_loop_M1 MonadLib.«break» glibc_slist_clean_merge_M_after_loop glibc_slist_clean_merge_M_loop_end at PreH2
    err_prog_nf in PreH2
    exact PreH2
  sep_apply (sllseg_sll head cursor l1 l2)
  Exists (l1++l2)
  entailer!

theorem proof_of_glibc_slist_clean_merge_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal.glibc_slist_clean_merge_return_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero y_3 l0_2 PreH1)
  Intros_p he
  subst l2 l3 l0_2
  have hg : glibc_slist_clean_merge_guardP ((l1,[x_3]),x_2::l0) := List.cons_ne_nil _ _
  have hs : safeExec ATrue (MonadErr.ret ((l1++[x_3,x_2])++l0)) X := by
    unfold glibc_slist_clean_merge_M_loop glibc_slist_clean_merge_M_loop_aux at PreH5
    err_unfold_loop in PreH5
    unfold glibc_slist_clean_merge_M_loop_body at PreH5
    err_prog_nf in PreH5
    err_safe_choice_r PreH5
    unfold glibc_slist_clean_merge_M_loop_M2 MonadLib.«break» glibc_slist_clean_merge_M_after_loop glibc_slist_clean_merge_M_loop_end at PreH5
    err_prog_nf in PreH5
    exact PreH5
  sep_apply (sllseg_len1 cursor x_3 y PreH6)
  sep_apply (sllseg_len1 y x_2 y_2 PreH4)
  have hm := sllseg_sllseg cursor y y_2 [x_3] [x_2]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg head cursor y_2 l1 [x_3,x_2])
  sep_apply (sllseg_sll head y_2 (l1++[x_3,x_2]) l0)
  Exists ((l1++[x_3,x_2])++l0)
  entailer!

theorem proof_of_glibc_slist_clean_merge_return_wit_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal.glibc_slist_clean_merge_return_wit_3 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH1)
  Intros_p he
  subst l1
  unfold glibc_slist_clean_merge_M glibc_slist_clean_merge_M_loop_before at PreH2
  err_prog_nf in PreH2
  Exists l2
  entailer!

theorem proof_of_glibc_slist_clean_merge_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_goal.glibc_slist_clean_merge_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := fun r _ => r.Perm (l1++l2)
  have hs : safeExec ATrue (glibc_slist_clean_merge_M l1 l2) X := by
    have ht := glibc_slist_clean_merge_M_Hoare l1 l2
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1 l2
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l3
  pureIntros
  have hp : l3.Perm (l1++l2) := by
    have hr : safeExec ATrue (MonadErr.ret l3) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 l3 s ⟨rfl,rfl⟩
  Exists l3
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_proof_manual
