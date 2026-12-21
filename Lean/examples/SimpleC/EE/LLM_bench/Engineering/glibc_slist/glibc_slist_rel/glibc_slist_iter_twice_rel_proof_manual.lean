import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

private theorem iter_step_one (pref : List Int) (s v : Int) (X : MretTy → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_twice_M_loop pref ([v]) s) glibc_slist_clean_iter_twice_M_loop_end) X) :
    (-2147483648 ≤ s+v ∧ s+v ≤ 2147483647) ∧
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_twice_M_loop (pref++[v]) [] (s+v)) glibc_slist_clean_iter_twice_M_loop_end) X := by
  have hg : glibc_slist_clean_iter_twice_guardP ((pref,[v]),s) := List.cons_ne_nil _ _
  unfold glibc_slist_clean_iter_twice_M_loop glibc_slist_clean_iter_twice_M_loop_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_iter_twice_M_loop_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_iter_twice_M_loop_M2 at h
  err_prog_nf in h
  rcases safeExec_assert_seq _ _ _ _ h with ⟨hb,ht⟩
  refine ⟨hb,?_⟩
  unfold MonadLib.«continue» at ht
  err_prog_nf in ht
  exact ht

private theorem iter_step_two (pref rest : List Int) (s v w : Int) (X : MretTy → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_twice_M_loop pref (v::w::rest) s) glibc_slist_clean_iter_twice_M_loop_end) X) :
    (-2147483648 ≤ s+v ∧ s+v ≤ 2147483647) ∧
    (-2147483648 ≤ s+v+w ∧ s+v+w ≤ 2147483647) ∧
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_twice_M_loop (pref++[v,w]) rest (s+v+w)) glibc_slist_clean_iter_twice_M_loop_end) X := by
  have hg : glibc_slist_clean_iter_twice_guardP ((pref,v::w::rest),s) := List.cons_ne_nil _ _
  unfold glibc_slist_clean_iter_twice_M_loop glibc_slist_clean_iter_twice_M_loop_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_iter_twice_M_loop_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_iter_twice_M_loop_M2 at h
  err_prog_nf in h
  rcases safeExec_assert_seq _ _ _ _ h with ⟨hb,ht⟩
  err_prog_nf in ht
  rcases safeExec_assert_seq _ _ _ _ ht with ⟨hb2,ht⟩
  refine ⟨hb,hb2,?_⟩
  unfold MonadLib.«continue» at ht
  err_prog_nf in ht
  exact ht

theorem proof_of_glibc_slist_clean_iter_twice_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_entail_wit_1 := by
  left
  pre_process
  unfold glibc_slist_clean_iter_twice_M glibc_slist_clean_iter_twice_M_loop_before at PreH2
  err_prog_nf in PreH2
  Exists ([] : List Int) l1
  simp only [sllseg]
  entailer!

theorem proof_of_glibc_slist_clean_iter_twice_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x_2 l2 PreH1)
  Intros_p he
  subst l2
  have hg : ¬glibc_slist_clean_iter_twice_guardP ((l1_2,[]),s) := fun h => h rfl
  have hs : safeExec ATrue (MonadErr.ret (l1_2,s)) X := by
    unfold glibc_slist_clean_iter_twice_M_loop glibc_slist_clean_iter_twice_M_loop_aux at PreH2
    err_unfold_loop in PreH2
    unfold glibc_slist_clean_iter_twice_M_loop_body at PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2
    unfold glibc_slist_clean_iter_twice_M_loop_M1 MonadLib.«break» glibc_slist_clean_iter_twice_M_loop_end at PreH2
    err_prog_nf in PreH2
    simpa only [List.append_nil] using PreH2
  Exists l1_2 s
  entailer!
  subst x_2
  have hm := sllseg_sll x 0 l1_2 []
  simp only [sll.eq_1,List.append_nil] at hm
  sep_apply_right hm
  entailer!

theorem proof_of_glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec := by
  pre_process
  have hrange : range l1 := by assumption
  let X : (List Int × Int) → Unit → Prop := fun r _ => r = (l1,list_sum l1)
  have hs : safeExec ATrue (glibc_slist_clean_iter_twice_M l1) X := by
    have ht := glibc_slist_clean_iter_twice_M_Hoare l1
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
theorem proof_of_glibc_slist_clean_iter_twice_safety_wit_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_safety_wit_3 := by
  left
  pre_process
  subst l2
  have hb : -2147483648 ≤ s+x_3 ∧ s+x_3 ≤ 2147483647 := by
    cases l0 with
    | nil => exact (iter_step_one l1_2 s x_3 X PreH3).1
    | cons w rest => exact (iter_step_two l1_2 rest s x_3 w X PreH3).1
  entailer!

theorem proof_of_glibc_slist_clean_iter_twice_safety_wit_5 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_safety_wit_5 := by
  left
  pre_process
  subst l2 l0
  have hb := (iter_step_two l1_2 l0_2 s x_3 x_4 X PreH5).2.1
  entailer!

theorem proof_of_glibc_slist_clean_iter_twice_entail_wit_2_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_entail_wit_2_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l0
  have hs := (iter_step_two l1_2 l0_2 s x_3 x_4 X PreH5).2.2
  sep_apply (sllseg_len1 x_2 x_3 y PreH4)
  sep_apply (sllseg_len1 y x_4 y_2 PreH2)
  sep_apply (sllseg_sllseg x x_2 y l1_2 [x_3])
  sep_apply (sllseg_sllseg x y y_2 (l1_2++[x_3]) [x_4])
  Exists (l1_2++[x_3,x_4]) l0_2
  simp only [List.append_assoc,List.singleton_append]
  entailer!

theorem proof_of_glibc_slist_clean_iter_twice_entail_wit_2_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_goal.glibc_slist_clean_iter_twice_entail_wit_2_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero y l0 PreH1)
  Intros_p he
  subst l2 l0
  have hs := (iter_step_one l1_2 s x_3 X PreH4).2
  sep_apply (sllseg_len1 x_2 x_3 y PreH3)
  sep_apply (sllseg_sllseg x x_2 y l1_2 [x_3])
  Exists (l1_2++[x_3]) ([] : List Int)
  simp only [sll.eq_1]
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_proof_manual
