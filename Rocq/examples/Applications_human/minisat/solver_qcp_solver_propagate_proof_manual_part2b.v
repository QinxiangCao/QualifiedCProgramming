From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_solver_propagate_c_program.
From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Reals.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Local Open Scope sac.


Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_proof_common.

Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_solver_propagate_goal.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_proof_automation.
Set Default Goal Selector "!".

Lemma proof_of_solver_propagate_which_implies_wit_59 : solver_propagate_which_implies_wit_59.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH8 as Hph.
  unfold propagation_watch_scan_physical in Hph.
  destruct Hph as [Hinv [Hmem [Hkept [Hprefix Hmemlen]]]].
  assert (HS : sizeof(PTR) > 0) by (change (sizeof (PTR)) with ptr_size_Z; solve_arch).
  assert (Hii_ge : ii >= Zlength source_words).
  { subst i endvar.
    destruct (Z_lt_ge_dec ii (Zlength source_words)) as [Hlt | Hge]; [|exact Hge].
    exfalso. assert (ii * sizeof(PTR) < Zlength source_words * sizeof(PTR)) by nia. lia. }
  assert (Hrest_len : Zlength rest = 0).
  { rewrite Hmem in Hmemlen. rewrite app_assoc, Zlength_app in Hmemlen.
    pose proof (Zlength_nonneg rest). lia. }
  assert (Hrest : rest = nil).
  { destruct rest as [|x rest']; [reflexivity|].
    rewrite Zlength_cons in Hrest_len. pose proof (Zlength_nonneg rest'). lia. }
  subst rest.
  assert (Hii : ii = Zlength source_words).
  { rewrite app_nil_r in Hmem. rewrite Hmem in Hmemlen. lia. }
  rewrite app_nil_r in PreH9.
  subst logical_words.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [auto | lia | subst; lia].
Qed.



Lemma proof_of_solver_propagate_entail_wit_9_2_scan_move : solver_propagate_entail_wit_9_2_scan_move.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( propagation_watch_scan_physical source_words retained moved rest garbage watch_memory ii jj )
      as H_propagation_watch_scan_physical.
  bind_fact ( binary_watch_copy_progress watch_memory raw_prefix scan_current raw_suffix ii jj copy_src copy_dst
      copy_memory )
      as H_binary_watch_copy_progress.
  assert (Hcursor : copy_src < Zlength source_words).
  { change (sizeof (PTR)) with ptr_size_Z in *. solve_arch. }
  assert (Hwatch_len : Zlength watch_memory = Zlength source_words).
  { pose proof H_propagation_watch_scan_physical as Hphysical_len.
    unfold propagation_watch_scan_physical in Hphysical_len.
    tauto. }
  assert (Hcursor_words : copy_src < Zlength watch_memory) by lia.
  pose proof (ms_binary_watch_copy_step__common
    watch_memory raw_prefix scan_current raw_suffix
    ii jj copy_src copy_dst copy_memory
    H_binary_watch_copy_progress Hcursor_words) as Hprogress_next.
  bind_fact (Zlength copy_memory = Zlength source_words) as Hcopy_len.
  sep_apply PtrArray.full_to_seg.
  sep_apply (PtrArray.seg_merge_to_full begin 0
    (copy_dst + 1) (copy_src + 1)); try lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  replace (copy_src + 1 - 0) with (copy_src + 1) by lia.
  sep_apply PtrArray.full_to_seg.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply (PtrArray.seg_merge_to_full begin 0
    (copy_src + 1) (Zlength source_words)); try lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  replace (Zlength source_words - 0) with (Zlength source_words) by lia.
  set (newmem := replace_Znth copy_dst (Znth copy_src copy_memory 0) copy_memory).
  assert (Hnewlen : Zlength newmem = Zlength source_words)
    by (subst newmem; rewrite Zlength_replace_Znth; lia).
  lazymatch goal with
  | |- context [PtrArray.full begin (Zlength source_words) ?LL] =>
      assert (Heq : LL = newmem)
  end.
  { subst newmem.
    rewrite (replace_Znth_split copy_dst (Znth copy_src copy_memory 0) copy_memory) by lia.
    rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
    rewrite Zlength_sublist by lia.
    replace (copy_src - (copy_dst + 1) -
      (copy_src - (copy_dst + 1))) with 0 by lia.
    rewrite Znth0_cons.
    rewrite replace_Znth_app_r by
      (rewrite Zlength_sublist by lia; lia).
    rewrite replace_Znth_nothing by
      (rewrite Zlength_sublist by lia; lia).
    rewrite Zlength_sublist by lia.
    replace (copy_dst - (copy_dst - 0)) with 0 by lia.
    simpl.
    assert (Htail :
      sublist (copy_dst + 1) (Zlength copy_memory) copy_memory =
      (sublist (copy_dst + 1) copy_src copy_memory ++
        (Znth copy_src copy_memory 0 :: nil)) ++
      sublist (copy_src + 1) (Zlength copy_memory) copy_memory).
    { rewrite (sublist_split (copy_dst + 1)
        (Zlength copy_memory) (copy_src + 1) copy_memory) by lia.
      rewrite (sublist_split (copy_dst + 1)
        (copy_src + 1) copy_src copy_memory) by lia.
      rewrite (sublist_single 0 copy_src copy_memory) by lia.
      reflexivity. }
    rewrite <- Hcopy_len, Htail.
    rewrite <- !app_assoc.
    reflexivity. }
  rewrite Heq.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) newmem).
  sep_apply (Vecp.rep_ptr_intro ws begin newmem cap).
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  Exists scratch_base scratch_lits newmem (copy_src + 1) (copy_dst + 1).
  Intros.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [auto | lia].
Qed.



Lemma proof_of_solver_propagate_entail_wit_11_8_scan_same : solver_propagate_entail_wit_11_8_scan_same.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap).
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  msat_propagate_scan_step_close 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_5_scan_move : solver_propagate_entail_wit_12_5_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  msat_propagate_scan_step_close 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_9_scan_move : solver_propagate_entail_wit_12_9_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  msat_propagate_scan_step_close_nested_addr 0 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_12_real_satisfied : solver_propagate_entail_wit_20_12_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_17_real_satisfied : solver_propagate_entail_wit_20_17_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_23_real_satisfied : solver_propagate_entail_wit_20_23_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_28_2 : solver_propagate_entail_wit_28_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (propagation_scan_finish_step__shared_solver_propagate_normal
    s levels_entry assigns_entry M0 K A_arr F n
    i endvar p confl ws begin j Mscan watch_memory logical_words
    scan_wm
    retained moved rest garbage ii jj prop_count simp_count rsn_scan trl_scan
    wlists_entry Mentry source_words begin begin) as Hfinish.
  (* Match the current postcondition: model, reasons, levels, trail. *)
  repeat lazymatch type of Hfinish with
  | ?P -> _ =>
      let Hp := fresh "Hfinish_arg" in
      assert (Hp : P) by (first [assumption | reflexivity | congruence]);
      specialize (Hfinish Hp); clear Hp
  end;
  lazymatch goal with
  | |- _ |-- ?T =>
      lazymatch type of Hfinish with
      | _ |-- ?R =>
          assert (Hcut : R ** (((( &( "l_Undef" ) )) # Char |-> 0) **
            ((( &( "true" ) )) # Int |-> 1)) |-- T)
      end
  end.
  {
    Split.
    - Left.
      let a := fresh "trl" in
      let b := fresh "rsn" in
      let c := fresh "Mfinish" in
      let d := fresh "lvl" in
      Intros a b c d;
      unfold propagation_scan_finish_arm_normal;
      Intros;
      Exists c b d a;
      msat_manual_entailer_with lia.
    - Right.
      let a := fresh "trl" in
      let b := fresh "rsn" in
      let c := fresh "Mfinish" in
      let d := fresh "lvl" in
      Intros a b c d;
      unfold propagation_scan_finish_arm_normal;
      Intros;
      Exists c b d a;
      msat_manual_entailer_with lia.
  }
  sep_apply_r_atomic Hcut.
  sep_apply_r_atomic Hfinish.
  msat_manual_entailer_with lia.
Qed.



Lemma proof_of_solver_propagate_entail_wit_29_2 : solver_propagate_entail_wit_29_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_propagate_open_at, stats_propagations, stats_inspects in *.
  bind_fact (lvl_finish = levels_entry) as H_lvl_finish.
  Exists Mfinish rsn_finish trl_finish.
  split_pure_spatial.
  - rewrite <- H_lvl_finish; set_String_name.
    cancel (solver_propagate_frame s Mfinish).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_89_binary_keep_pure : solver_propagate_partial_solve_wit_89_binary_keep_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst retval.
  assert (Htlen : Zlength tagged_memory = Zlength watch_memory).
  {
    rewrite PreH9.
    apply Zlength_replace_Znth.
  }
  rewrite <- PreH9.
  repeat match goal with H : Znth ?i ?l 0 = scan_current |- context [Znth ?i ?l 0] => rewrite H end.
  repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with H : Znth ?i ?l 0 = scan_current |- context [Znth ?i ?l 0] => rewrite H end.
  split_pures; dump_pre_spatial.
  all: try lia.
  all: rewrite PreH6, PreH8; lia.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_95_binary_keep_pure : solver_propagate_partial_solve_wit_95_binary_keep_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold stats_propagations, stats_inspects.
  msat_propagation_keep_scan_key ltac:((dump_pre_spatial; try assumption)).
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_301_scan_same_pure : solver_propagate_partial_solve_wit_301_scan_same_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_315_scan_move_pure : solver_propagate_partial_solve_wit_315_scan_move_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_3 : solver_propagate_which_implies_wit_3.
Proof.
LLM_pre_process ltac:(lia || int_auto).
bind_fact ( solver_propagation_inv n F A_arr K M1 ) as H_solver_propagation_inv.
  bind_fact ( p = Znth (mt_qhead (ms_core M1)) (mt_trail (ms_core M1)) 0 ) as H_p.
  pose proof H_solver_propagation_inv as [_ Hprop].
  destruct K as [A_inst | A_proc].
  - destruct Hprop as [Hweak _ _ _ _].
    pose proof (msw_trail_wf Hweak) as Hwf.
    pose proof (msw_size Hweak) as Hn.
    pose proof (msw_shape Hweak) as Hshape.
    assert (Hidx :
      0 <= mt_qhead (ms_core M1) < Zlength (mt_trail (ms_core M1))).
    { unfold solver_shape in Hshape. lia. }
    pose proof (Forall_Znth_elim _ _ _ 0 _ (mtw_trail_lits Hwf) Hidx)
      as Hlit.
    rewrite <- H_p in Hlit.
    unfold lit_wf_c in Hlit.
    unfold solver_wlists_handle.
    (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
  - destruct Hprop as [Hweak _ _ _ _].
    pose proof (msa_trail_wf Hweak) as Hwf.
    pose proof (msa_size Hweak) as Hn.
    pose proof (msa_shape Hweak) as Hshape.
    assert (Hidx :
      0 <= mt_qhead (ms_core M1) < Zlength (mt_trail (ms_core M1))).
    { unfold solver_shape in Hshape. lia. }
    pose proof (Forall_Znth_elim _ _ _ 0 _ (mtw_trail_lits Hwf) Hidx)
      as Hlit.
    rewrite <- H_p in Hlit.
    unfold lit_wf_c in Hlit.
    unfold solver_wlists_handle.
    msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_11 : solver_propagate_which_implies_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth ii (Znth ii tagged_memory 0) tagged_memory).
  msat_propagate_ptr_missing_merge begin ii source_words tagged_memory i;
    msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_solver_propagate_which_implies_wit_14 : solver_propagate_which_implies_wit_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold clause_lits_pointer in *.
  subst confl scratch_base0.
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_18 : solver_propagate_which_implies_wit_18.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hl : enq_l = tag_lit scan_current) by lia.
  assert (Hr : enq_reason = tag_of_lit p_v) by lia.
  subst enq_l enq_reason.
  unfold enqueue_post_at.
  Intros qtail' assigns' levels' reasons' trail'.
  assert (Hret : enq_ret = 1).
  {
    unfold enqueue_transition in H.
    destruct H as [H | [H | H]];
      decompose [and] H; lia.
  }
  subst enq_ret.
  Exists qtail' assigns' levels' reasons' trail'.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_41 : solver_propagate_which_implies_wit_41.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i.
  sep_apply_l_atomic (PtrArray.full_split_to_missing_i begin ii
    (Zlength source_words) candidate_post_memory 0 ltac:(lia)).
  rewrite PreH4.
  split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_13_pure : solver_propagate_partial_solve_wit_13_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold stats_propagations, stats_inspects in *.
  assert (HS : sizeof(PTR) > 0) by
    (change (sizeof(PTR)) with ptr_size_Z; solve_arch).
  assert (Hii : ii < Zlength source_words) by nia.
  subst endvar i j.
  rewrite <- PreH16 in *.
  sep_apply (Vecp.rep_ptr_open ws begin watch_memory).
  Intros cap.
  sep_apply (Vecp.rep_at_open ws begin watch_memory cap).
  Intros.
  Exists cap.
  sep_apply (PtrArray.seg_to_full
    begin 0 (Zlength watch_memory) watch_memory).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  Intros.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [auto | lia | nia | tauto].
Qed.
