import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_list_tail_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_goal.list_tail_entail_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (sll_not_zero' x l1 PreH1)
  Intros_p hn
  have hsafe : safeExec ATrue (MonadErr.bind (list_tail_M_loop [] l1) list_tail_M_loop_end) X := by
    unfold list_tail_M list_tail_M_loop_before at PreH2
    err_prog_nf in PreH2
    err_safe_step PreH2
    exact PreH2
  Exists ([] : List Int) l1
  simp only [sllseg]
  entailer!

theorem proof_of_list_tail_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_goal.list_tail_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2
  prop_apply (sll_not_zero' y l0 PreH1)
  Intros_p hn
  have hsafe : safeExec ATrue (MonadErr.bind (list_tail_M_loop (l1++[x_3]) l0) list_tail_M_loop_end) X := by
    unfold list_tail_M_loop list_tail_M_loop_aux at PreH3
    err_unfold_loop in PreH3
    unfold list_tail_M_loop_body list_tail_guardP at PreH3
    err_prog_nf in PreH3
    err_safe_choice_r PreH3
    unfold list_tail_M_loop_M2 MonadLib.«continue» at PreH3
    err_prog_nf in PreH3
    exact PreH3
  Exists (l1 ++ [x_3]) l0
  entailer!
  sep_apply_right (sllseg_sllseg x x_2 y l1 [x_3])
  sep_apply_right (sllseg_len1 x_2 x_3 y PreH4)
  entailer!

theorem proof_of_list_tail_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_goal.list_tail_return_wit_1 := by
  right
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst y l2
  sep_apply (sll_zero 0 l0 rfl)
  Intros_p he
  subst l0
  entailer!
  unfold list_tail_M_loop list_tail_M_loop_aux at PreH3
  err_unfold_loop in PreH3
  unfold list_tail_M_loop_body list_tail_guardP at PreH3
  err_prog_nf in PreH3
  err_safe_choice_l PreH3
  unfold list_tail_M_loop_M1 list_tail_M_loop_end MonadLib.«break» at PreH3
  err_prog_nf in PreH3
  exact PreH3

theorem proof_of_list_tail_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_goal.list_tail_low_level_spec_entail_high_level_spec := by
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (sll_not_zero' x l1 (by assumption))
  Intros_p hn
  let X : (List Int × Int) → Unit → Prop := fun r _ => l1 = r.1 ++ [r.2]
  have hs : safeExec ATrue (list_tail_M l1) X := by
    have ht := list_tail_M_Hoare l1 hn
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l2 v
  pureIntros
  have he : l1 = l2 ++ [v] := by
    have hr : safeExec ATrue (MonadErr.ret (l2,v)) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 (l2,v) s ⟨rfl,rfl⟩
  Exists l2 v
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_proof_manual
