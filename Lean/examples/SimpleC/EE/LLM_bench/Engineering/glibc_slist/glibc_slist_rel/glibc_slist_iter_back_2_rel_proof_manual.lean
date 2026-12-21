import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_lib
open MonadLib MonadLib.MonadErr
open scoped SimpleC.SL.SAC MonadNotation
local instance : SacContext := ⟨naive_C_Rules⟩

private theorem seg_self
    (p : Int) (l tail : List Int) :
    sllseg p p l ** sll p tail |-- “ l = [] ” && sll p tail := by
  cases l with
  | nil => rw [sllseg.eq_1]; entailer!
  | cons a l =>
    cases tail with
    | nil =>
      rw [sllseg.eq_2,sll.eq_1]
      Intros q
      pureIntros
      contradiction
    | cons b tail =>
      rw [sllseg.eq_2,sll.eq_2]
      Intros q q'
      sep_apply (naive_C_Rules.dup_store_int (data_addr p) a b)
      entailer!

private theorem range_nil : range ([] : List Int) := by
  constructor
  · decide
  · intro x hx; cases hx

private theorem range_sublist (a b : List Int) (h : a.Sublist b) (hr : range b) : range a := by
  rcases hr with ⟨hl,hv⟩
  constructor
  · have hle := h.length_le; omega
  · exact fun x hx => hv x (h.subset hx)

private theorem outer_start (rest done : List Int) (s : Int) (X : MretTy → Unit → Prop)
    (hn : rest ≠ [])
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1 rest s)
      (glibc_slist_clean_iter_back_2_M_loop1_end (rest++done))) X) :
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2 rest s)
      (glibc_slist_clean_iter_back_2_M_loop2_cont (rest++done) rest s)) X := by
  have hg : glibc_slist_clean_iter_back_2_loop1_guardP (rest,s) := hn
  unfold glibc_slist_clean_iter_back_2_M_loop1 glibc_slist_clean_iter_back_2_M_loop1_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_iter_back_2_M_loop1_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_iter_back_2_M_loop1_M2 glibc_slist_clean_iter_back_2_M_loop1_to_inner_2 MonadLib.«continue» at h
  err_prog_nf in h
  unfold glibc_slist_clean_iter_back_2_M_loop2_cont glibc_slist_clean_iter_back_2_M_loop2
  err_prog_nf
  apply safeExec_proequiv _ _ _ _ ?_ h
  apply bind_equiv
  · exact ⟨fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩
  · intro r
    apply bind_equiv
    · exact ⟨fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩
    · intro a
      exact bind_ret_l _ _

private theorem inner_step (pref done rest : List Int) (s v w : Int) (X : MretTy → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2 (v::w::rest) s)
      (glibc_slist_clean_iter_back_2_M_loop2_cont ((pref++v::w::rest)++done) (pref++v::w::rest) s)) X) :
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2 (w::rest) s)
      (glibc_slist_clean_iter_back_2_M_loop2_cont (((pref++[v])++w::rest)++done) ((pref++[v])++w::rest) s)) X := by
  have hg : glibc_slist_clean_iter_back_2_loop2_guardP (v::w::rest,s) := trivial
  unfold glibc_slist_clean_iter_back_2_M_loop2 glibc_slist_clean_iter_back_2_M_loop2_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_iter_back_2_M_loop2_body at h
  err_prog_nf in h
  err_safe_choice_r h
  unfold glibc_slist_clean_iter_back_2_M_loop2_M2 MonadLib.«continue» at h
  err_prog_nf in h
  simpa only [List.append_assoc,List.singleton_append] using h

private theorem inner_finish (pref done : List Int) (s v : Int) (X : MretTy → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2 [v] s)
      (glibc_slist_clean_iter_back_2_M_loop2_cont ((pref++[v])++done) (pref++[v]) s)) X) :
    (-2147483648 ≤ s+v ∧ s+v ≤ 2147483647) ∧
    safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1 pref (s+v))
      (glibc_slist_clean_iter_back_2_M_loop1_end (pref++v::done))) X := by
  have hg : ¬glibc_slist_clean_iter_back_2_loop2_guardP ([v],s) := id
  unfold glibc_slist_clean_iter_back_2_M_loop2 glibc_slist_clean_iter_back_2_M_loop2_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_iter_back_2_M_loop2_body at h
  err_prog_nf in h
  err_safe_choice_l h
  unfold glibc_slist_clean_iter_back_2_M_loop2_M1 at h
  err_prog_nf in h
  rcases safeExec_assert_seq _ _ _ _ h with ⟨hb,ht⟩
  refine ⟨hb,?_⟩
  unfold MonadLib.«break» glibc_slist_clean_iter_back_2_M_loop2_cont glibc_slist_clean_iter_back_2_M_loop1_after_inner_2 at ht
  err_prog_nf in ht
  have ht := (safeExec_assert_seq _ _ _ _ ht).2
  err_prog_nf in ht
  simpa only [front_and_last_app_singleton,List.append_assoc,List.singleton_append] using ht

private theorem outer_finish (done : List Int) (s : Int) (X : MretTy → Unit → Prop)
    (h : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1 [] s)
      (glibc_slist_clean_iter_back_2_M_loop1_end done)) X) :
    safeExec ATrue (MonadErr.ret (done,s)) X := by
  have hg : ¬glibc_slist_clean_iter_back_2_loop1_guardP ([],s) := fun h => h rfl
  unfold glibc_slist_clean_iter_back_2_M_loop1 glibc_slist_clean_iter_back_2_M_loop1_aux at h
  err_unfold_loop in h
  unfold glibc_slist_clean_iter_back_2_M_loop1_body at h
  err_prog_nf in h
  err_safe_choice_l h
  unfold glibc_slist_clean_iter_back_2_M_loop1_M1 MonadLib.«break» glibc_slist_clean_iter_back_2_M_loop1_end at h
  err_prog_nf in h
  exact h

theorem proof_of_glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec := by
  pre_process
  have hrange : range l1 := by assumption
  let X : (List Int × Int) → Unit → Prop := fun r _ => r = (l1,list_sum l1)
  have hs : safeExec ATrue (glibc_slist_clean_iter_back_2_M l1) X := by
    have ht := glibc_slist_clean_iter_back_2_M_Hoare l1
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
theorem proof_of_glibc_slist_clean_iter_back_2_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_entail_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hs : safeExec ATrue (MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1 l1 0)
      (glibc_slist_clean_iter_back_2_M_loop1_end (l1++[]))) X := by
    unfold glibc_slist_clean_iter_back_2_M glibc_slist_clean_iter_back_2_M_loop1_before at PreH2
    err_prog_nf in PreH2
    simpa only [List.append_nil] using PreH2
  Exists l1 ([] : List Int)
  rw [sll.eq_1]
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_2_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  cases l1_1 with
  | nil => rw [sllseg.eq_1]; Intros; contradiction
  | cons v rest =>
    have hs := outer_start (v::rest) ldone s X (List.cons_ne_nil _ _) PreH2
    rw [sllseg.eq_2]
    Intros y
    Exists ([] : List Int) (v::rest) ldone y v rest
    simp only [List.nil_append,sllseg.eq_1,glibc_slist_clean_iter_back_2_prev_case]
    have hn := range_nil
    entailer!

theorem proof_of_glibc_slist_clean_iter_back_2_entail_wit_3 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_entail_wit_3 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l2_1
  cases lrest with
  | nil => rw [sllseg.eq_1]; Intros; contradiction
  | cons w rest =>
    have hs := inner_step lpre ldone rest s v w X PreH3
    have hr : range (w::rest) := range_sublist _ _ (List.sublist_cons_self _ _) PreH7
    have hp : range (lpre++[v]) := range_sublist _ _ (List.Sublist.append_left (List.Sublist.cons_cons v (List.nil_sublist _)) lpre) PreH8
    have ha : range ((lpre++[v])++w::rest) := by
      simpa only [List.append_assoc,List.singleton_append] using PreH8
    rw [sllseg.eq_2]
    Intros ynext
    have hc : glibc_slist_clean_iter_back_2_prev_case node (lpre++[v]) y x := fun h => False.elim (PreH4 h)
    Exists (lpre++[v]) (w::rest) ldone ynext w rest
    entailer!
    sep_apply (sllseg_len1 node v y PreH4)
    sep_apply (sllseg_sllseg x node y lpre [v])
    entailer!

theorem proof_of_glibc_slist_clean_iter_back_2_safety_wit_4 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_safety_wit_4 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst y l2_1
  sep_apply (seg_self st lrest ldone)
  Intros_p he
  subst lrest
  have hb := (inner_finish lpre ldone s v X PreH3).1
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_2_entail_wit_4 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_entail_wit_4 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst p y l2_1
  rcases PreH13 rfl with ⟨hp,hn⟩
  subst lpre node
  sep_apply (seg_self st lrest ldone)
  Intros_p he
  subst lrest
  have ht := (inner_finish [] ldone s v X PreH4).2
  have hs := outer_finish (v::ldone) (s+v) X ht
  Exists ldone v
  rw [sllseg.eq_1,sll.eq_2]
  Exists st
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_2_entail_wit_5 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_entail_wit_5 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst y l2_1
  sep_apply (seg_self st lrest ldone)
  Intros_p he
  subst lrest
  rcases inner_finish lpre ldone s v X PreH4 with ⟨hb,hs⟩
  Exists lpre (v::ldone)
  entailer!
  rw [sll.eq_2]
  Exists st
  sep_apply (SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 p)
  sep_apply (SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes SacContext.endian SacContext.rules _ 4 node)
  entailer!

theorem proof_of_glibc_slist_clean_iter_back_2_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_goal.glibc_slist_clean_iter_back_2_return_wit_1 := by
  left
  pre_process
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst x
  sep_apply (seg_self st l1_1 ldone)
  Intros_p he
  subst l1_1
  have hs := outer_finish ldone s X PreH2
  Exists ldone s
  entailer!

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_proof_manual
