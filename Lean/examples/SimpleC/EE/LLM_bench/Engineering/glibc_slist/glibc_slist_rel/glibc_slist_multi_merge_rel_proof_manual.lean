import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

private theorem step_y_more (pref rest other cs : List Int) (c n d : Int) (X : List Int → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop pref (c::(d::cs)) (n::rest) other) glibc_slist_clean_multi_merge_M_loop_end) X) :
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (pref++[c,n]) (d::cs) rest other) glibc_slist_clean_multi_merge_M_loop_end) X := by
  have hg : glibc_slist_clean_multi_merge_guardP (((pref,c::(d::cs)),n::rest),other) := Or.inl (List.cons_ne_nil _ _)
  have hn : n::rest ≠ [] := List.cons_ne_nil _ _
  unfold glibc_slist_clean_multi_merge_M_loop glibc_slist_clean_multi_merge_M_loop_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_multi_merge_M_loop_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_multi_merge_M_loop_M2 at h
  err_prog_nf in h
  err_safe_choice_l h
  unfold MonadLib.«continue» at h
  err_prog_nf in h
  exact h

private theorem step_y_last (pref rest other cs : List Int) (c n d : Int) (X : List Int → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop pref (c::[]) (n::rest) other) glibc_slist_clean_multi_merge_M_loop_end) X) :
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (pref++[c]) [n] rest other) glibc_slist_clean_multi_merge_M_loop_end) X := by
  have hg : glibc_slist_clean_multi_merge_guardP (((pref,c::[]),n::rest),other) := Or.inl (List.cons_ne_nil _ _)
  have hn : n::rest ≠ [] := List.cons_ne_nil _ _
  unfold glibc_slist_clean_multi_merge_M_loop glibc_slist_clean_multi_merge_M_loop_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_multi_merge_M_loop_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_multi_merge_M_loop_M2 at h
  err_prog_nf in h
  err_safe_choice_l h
  unfold MonadLib.«continue» at h
  err_prog_nf in h
  exact h

private theorem step_z_more (pref rest other cs : List Int) (c n d : Int) (X : List Int → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop pref (c::(d::cs)) other (n::rest)) glibc_slist_clean_multi_merge_M_loop_end) X) :
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (pref++[c,n]) (d::cs) other rest) glibc_slist_clean_multi_merge_M_loop_end) X := by
  have hg : glibc_slist_clean_multi_merge_guardP (((pref,c::(d::cs)),other),n::rest) := Or.inr (List.cons_ne_nil _ _)
  have hn : n::rest ≠ [] := List.cons_ne_nil _ _
  unfold glibc_slist_clean_multi_merge_M_loop glibc_slist_clean_multi_merge_M_loop_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_multi_merge_M_loop_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_multi_merge_M_loop_M2 at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold MonadLib.«continue» at h
  err_prog_nf in h
  exact h

private theorem step_z_last (pref rest other cs : List Int) (c n d : Int) (X : List Int → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop pref (c::[]) other (n::rest)) glibc_slist_clean_multi_merge_M_loop_end) X) :
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (pref++[c]) [n] other rest) glibc_slist_clean_multi_merge_M_loop_end) X := by
  have hg : glibc_slist_clean_multi_merge_guardP (((pref,c::[]),other),n::rest) := Or.inr (List.cons_ne_nil _ _)
  have hn : n::rest ≠ [] := List.cons_ne_nil _ _
  unfold glibc_slist_clean_multi_merge_M_loop glibc_slist_clean_multi_merge_M_loop_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_multi_merge_M_loop_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_multi_merge_M_loop_M2 at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold MonadLib.«continue» at h
  err_prog_nf in h
  exact h

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  prop_apply (sll_not_zero' y_3 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1++[x_4,x_3]) l0_2 l0 l4) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_y_more l1 l0 l4 cs x_4 x_3 d X PreH8
  sep_apply (sllseg_len1 cursor x_4 y PreH9)
  sep_apply (sllseg_len1 y x_3 y_3 PreH7)
  have hm := sllseg_sllseg cursor y y_3 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_3 l1 [x_4,x_3])
  Exists (l1++[x_4,x_3]) l0_2 l0 l4
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  prop_apply (sll_not_zero' y_4 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1_2++[x_4,x_3]) l0_2 l0 l4) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_y_more l1_2 l0 l4 cs x_4 x_3 d X PreH8
  sep_apply (sllseg_len1 cursor x_4 y_2 PreH9)
  sep_apply (sllseg_len1 y_2 x_3 y_4 PreH7)
  have hm := sllseg_sllseg cursor y_2 y_4 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_4 l1_2 [x_4,x_3])
  Exists (l1_2++[x_4,x_3]) l0_2 l0 l4
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y_2

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_3 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  prop_apply (sll_not_zero' y_3 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1++[x_4,x_3]) l0_2 l3 l0) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_z_more l1 l0 l3 cs x_4 x_3 d X PreH10
  sep_apply (sllseg_len1 cursor x_4 z PreH11)
  sep_apply (sllseg_len1 z x_3 y_3 PreH5)
  have hm := sllseg_sllseg cursor z y_3 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_3 l1 [x_4,x_3])
  Exists (l1++[x_4,x_3]) l0_2 l3 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_4 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_4 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  prop_apply (sll_not_zero' y_4 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1_2++[x_4,x_3]) l0_2 l3 l0) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_z_more l1_2 l0 l3 cs x_4 x_3 d X PreH10
  sep_apply (sllseg_len1 cursor x_4 z PreH11)
  sep_apply (sllseg_len1 z x_3 y_4 PreH5)
  have hm := sllseg_sllseg cursor z y_4 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_4 l1_2 [x_4,x_3])
  Exists (l1_2++[x_4,x_3]) l0_2 l3 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_5 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_5 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  prop_apply (sll_not_zero' y_3 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1++[x_4,x_3]) l0_2 l3 l0) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_z_more l1 l0 l3 cs x_4 x_3 d X PreH8
  sep_apply (sllseg_len1 cursor x_4 z PreH9)
  sep_apply (sllseg_len1 z x_3 y_3 PreH5)
  have hm := sllseg_sllseg cursor z y_3 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_3 l1 [x_4,x_3])
  Exists (l1++[x_4,x_3]) l0_2 l3 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_6 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_6 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  prop_apply (sll_not_zero' y_4 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1_2++[x_4,x_3]) l0_2 l3 l0) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_z_more l1_2 l0 l3 cs x_4 x_3 d X PreH8
  sep_apply (sllseg_len1 cursor x_4 z PreH9)
  sep_apply (sllseg_len1 z x_3 y_4 PreH5)
  have hm := sllseg_sllseg cursor z y_4 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_4 l1_2 [x_4,x_3])
  Exists (l1_2++[x_4,x_3]) l0_2 l3 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_7 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_7 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  prop_apply (sll_not_zero' y_4 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1_2++[x_4,x_3]) l0_2 l3 l0) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_z_more l1_2 l0 l3 cs x_4 x_3 d X PreH9
  sep_apply (sllseg_len1 cursor x_4 z PreH10)
  sep_apply (sllseg_len1 z x_3 y_4 PreH5)
  have hm := sllseg_sllseg cursor z y_4 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_4 l1_2 [x_4,x_3])
  Exists (l1_2++[x_4,x_3]) l0_2 l3 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_8 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_8 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  prop_apply (sll_not_zero' y_3 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1++[x_4,x_3]) l0_2 l3 l0) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_z_more l1 l0 l3 cs x_4 x_3 d X PreH9
  sep_apply (sllseg_len1 cursor x_4 z PreH10)
  sep_apply (sllseg_len1 z x_3 y_3 PreH5)
  have hm := sllseg_sllseg cursor z y_3 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_3 l1 [x_4,x_3])
  Exists (l1++[x_4,x_3]) l0_2 l3 l0
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_9 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_9 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  prop_apply (sll_not_zero' y_4 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1_2++[x_4,x_3]) l0_2 l0 l4) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_y_more l1_2 l0 l4 cs x_4 x_3 d X PreH8
  sep_apply (sllseg_len1 cursor x_4 y_2 PreH9)
  sep_apply (sllseg_len1 y_2 x_3 y_4 PreH5)
  have hm := sllseg_sllseg cursor y_2 y_4 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_4 l1_2 [x_4,x_3])
  Exists (l1_2++[x_4,x_3]) l0_2 l0 l4
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y_2

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_10 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_10 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  prop_apply (sll_not_zero' y_3 l0_2 PreH1)
  Intros_p hnonempty
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop (l1++[x_4,x_3]) l0_2 l0 l4) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l0_2 with
    | nil => exact False.elim (hnonempty rfl)
    | cons d cs => exact step_y_more l1 l0 l4 cs x_4 x_3 d X PreH8
  sep_apply (sllseg_len1 cursor x_4 y PreH9)
  sep_apply (sllseg_len1 y x_3 y_3 PreH5)
  have hm := sllseg_sllseg cursor y y_3 [x_4] [x_3]
  simp only [List.singleton_append] at hm
  sep_apply hm
  sep_apply (sllseg_sllseg x_2 cursor y_3 l1 [x_4,x_3])
  Exists (l1++[x_4,x_3]) l0_2 l0 l4
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_11 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_11 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  sep_apply (sll_zero y_3 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_y_last l1 l0 l4 [] x_4 x_3 0 X PreH8
  sep_apply (sllseg_len1 cursor x_4 y PreH9)
  sep_apply (sllseg_sllseg x_2 cursor y l1 [x_4])
  Exists (l1++[x_4]) [x_3] l0 l4
  rw [sll.eq_2]
  Exists y_3
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_12 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_12 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  sep_apply (sll_zero y_4 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_y_last l1_2 l0 l4 [] x_4 x_3 0 X PreH8
  sep_apply (sllseg_len1 cursor x_4 y_2 PreH9)
  sep_apply (sllseg_sllseg x_2 cursor y_2 l1_2 [x_4])
  Exists (l1_2++[x_4]) [x_3] l0 l4
  rw [sll.eq_2]
  Exists y_4
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y_2

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_13 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_13 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  sep_apply (sll_zero y_3 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_z_last l1 l0 l3 [] x_4 x_3 0 X PreH10
  sep_apply (sllseg_len1 cursor x_4 z PreH11)
  sep_apply (sllseg_sllseg x_2 cursor z l1 [x_4])
  Exists (l1++[x_4]) [x_3] l3 l0
  rw [sll.eq_2]
  Exists y_3
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_14 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_14 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  sep_apply (sll_zero y_4 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_z_last l1_2 l0 l3 [] x_4 x_3 0 X PreH10
  sep_apply (sllseg_len1 cursor x_4 z PreH11)
  sep_apply (sllseg_sllseg x_2 cursor z l1_2 [x_4])
  Exists (l1_2++[x_4]) [x_3] l3 l0
  rw [sll.eq_2]
  Exists y_4
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_15 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_15 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  sep_apply (sll_zero y_3 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_z_last l1 l0 l3 [] x_4 x_3 0 X PreH8
  sep_apply (sllseg_len1 cursor x_4 z PreH9)
  sep_apply (sllseg_sllseg x_2 cursor z l1 [x_4])
  Exists (l1++[x_4]) [x_3] l3 l0
  rw [sll.eq_2]
  Exists y_3
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_16 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_16 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  sep_apply (sll_zero y_4 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_z_last l1_2 l0 l3 [] x_4 x_3 0 X PreH8
  sep_apply (sllseg_len1 cursor x_4 z PreH9)
  sep_apply (sllseg_sllseg x_2 cursor z l1_2 [x_4])
  Exists (l1_2++[x_4]) [x_3] l3 l0
  rw [sll.eq_2]
  Exists y_4
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_17 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_17 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  sep_apply (sll_zero y_4 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_z_last l1_2 l0 l3 [] x_4 x_3 0 X PreH9
  sep_apply (sllseg_len1 cursor x_4 z PreH10)
  sep_apply (sllseg_sllseg x_2 cursor z l1_2 [x_4])
  Exists (l1_2++[x_4]) [x_3] l3 l0
  rw [sll.eq_2]
  Exists y_4
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_18 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_18 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l4
  sep_apply (sll_zero y_3 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_z_last l1 l0 l3 [] x_4 x_3 0 X PreH9
  sep_apply (sllseg_len1 cursor x_4 z PreH10)
  sep_apply (sllseg_sllseg x_2 cursor z l1 [x_4])
  Exists (l1++[x_4]) [x_3] l3 l0
  rw [sll.eq_2]
  Exists y_3
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 z

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_19 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_19 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  sep_apply (sll_zero y_4 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_y_last l1_2 l0 l4 [] x_4 x_3 0 X PreH8
  sep_apply (sllseg_len1 cursor x_4 y_2 PreH9)
  sep_apply (sllseg_sllseg x_2 cursor y_2 l1_2 [x_4])
  Exists (l1_2++[x_4]) [x_3] l0 l4
  rw [sll.eq_2]
  Exists y_4
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y_2

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_2_20 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_2_20 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2 l3
  sep_apply (sll_zero y_3 l0_2 PreH1)
  Intros_p he
  subst l0_2
  have hs := step_y_last l1 l0 l4 [] x_4 x_3 0 X PreH8
  sep_apply (sllseg_len1 cursor x_4 y PreH9)
  sep_apply (sllseg_sllseg x_2 cursor y l1 [x_4])
  Exists (l1++[x_4]) [x_3] l0 l4
  rw [sll.eq_2]
  Exists y_3
  simp only [sll.eq_1]
  entailer!
  exact SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 y
theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_1_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_1_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH2)
  Intros_p he
  subst l1
  prop_apply (sll_not_zero' y l2 PreH1)
  Intros_p hn
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop [] l2 [] l3) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l2 with
    | nil => exact False.elim (hn rfl)
    | cons c cs =>
      unfold glibc_slist_clean_multi_merge_M glibc_slist_clean_multi_merge_M_loop_before at PreH3
      err_prog_nf in PreH3
      exact PreH3
  Exists ([] : List Int) l2 ([] : List Int) l3
  simp only [sllseg,sll.eq_1]
  entailer!

theorem proof_of_glibc_slist_clean_multi_merge_entail_wit_1_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_entail_wit_1_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  prop_apply (sll_not_zero' x l1 PreH1)
  Intros_p hn
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_multi_merge_M_loop [] l1 l2 l3) glibc_slist_clean_multi_merge_M_loop_end) X := by
    cases l1 with
    | nil => exact False.elim (hn rfl)
    | cons c cs =>
      unfold glibc_slist_clean_multi_merge_M glibc_slist_clean_multi_merge_M_loop_before at PreH3
      err_prog_nf in PreH3
      exact PreH3
  Exists ([] : List Int) l1 l2 l3
  simp only [sllseg]
  entailer!

theorem proof_of_glibc_slist_clean_multi_merge_return_wit_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_return_wit_3 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH2)
  Intros_p he1
  sep_apply (sll_zero y l2 PreH1)
  Intros_p he2
  subst l1 l2
  unfold glibc_slist_clean_multi_merge_M glibc_slist_clean_multi_merge_M_loop_before at PreH3
  err_prog_nf in PreH3
  Exists l3
  entailer!

theorem proof_of_glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec := by
  pre_process
  let X : List Int → Unit → Prop := fun r _ => r.Perm ((l1++l2)++l3)
  have hs : safeExec ATrue (glibc_slist_clean_multi_merge_M l1 l2 l3) X := by
    have ht := glibc_slist_clean_multi_merge_M_Hoare l1 l2 l3
    exact ⟨(),trivial,ht.2 () trivial,fun r s hr => ht.1 r () s trivial hr⟩
  Exists X l1 l2 l3
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros l4
  pureIntros
  have hp : l4.Perm ((l1++l2)++l3) := by
    have hr : safeExec ATrue (MonadErr.ret l4) X := by assumption
    rcases hr with ⟨s,_,hr⟩
    exact hr.2 l4 s ⟨rfl,rfl⟩
  Exists l4
  simp only [List.append_assoc] at hp ⊢
  entailer!

theorem proof_of_glibc_slist_clean_multi_merge_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 PreH6)
  Intros_p hex
  subst l1
  sep_apply (sll_zero y_2 l3 PreH2)
  Intros_p hey
  sep_apply (sll_zero z l4 PreH1)
  Intros_p hez
  subst l3 l4
  have hg : ¬glibc_slist_clean_multi_merge_guardP (((l1_2,l2),[]),[]) := by
    intro h
    rcases h with h | h <;> exact h rfl
  have hs : safeExec ATrue (MonadErr.ret (l1_2++l2)) X := by
    unfold glibc_slist_clean_multi_merge_M_loop glibc_slist_clean_multi_merge_M_loop_aux at PreH3
    err_unfold_loop in PreH3
    unfold glibc_slist_clean_multi_merge_M_loop_body at PreH3
    err_prog_nf in PreH3
    err_safe_choice_l PreH3
    unfold glibc_slist_clean_multi_merge_M_loop_M1 MonadLib.«break» glibc_slist_clean_multi_merge_M_loop_end at PreH3
    err_prog_nf in PreH3
    exact PreH3
  sep_apply (sllseg_sll x_2 cursor l1_2 l2)
  Exists (l1_2++l2)
  entailer!

theorem proof_of_glibc_slist_clean_multi_merge_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal.glibc_slist_clean_multi_merge_return_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero y l3 PreH2)
  Intros_p hey
  sep_apply (sll_zero z l4 PreH1)
  Intros_p hez
  subst l3 l4
  have hg : ¬glibc_slist_clean_multi_merge_guardP (((l1,l2),[]),[]) := by
    intro h
    rcases h with h | h <;> exact h rfl
  have hs : safeExec ATrue (MonadErr.ret (l1++l2)) X := by
    unfold glibc_slist_clean_multi_merge_M_loop glibc_slist_clean_multi_merge_M_loop_aux at PreH3
    err_unfold_loop in PreH3
    unfold glibc_slist_clean_multi_merge_M_loop_body at PreH3
    err_prog_nf in PreH3
    err_safe_choice_l PreH3
    unfold glibc_slist_clean_multi_merge_M_loop_M1 MonadLib.«break» glibc_slist_clean_multi_merge_M_loop_end at PreH3
    err_prog_nf in PreH3
    exact PreH3
  sep_apply (sllseg_sll x_2 cursor l1 l2)
  Exists (l1++l2)
  entailer!
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_proof_manual
