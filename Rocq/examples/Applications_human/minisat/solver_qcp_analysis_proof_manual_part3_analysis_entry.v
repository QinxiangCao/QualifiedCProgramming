From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_analysis_c_program.
From SimpleC.Verification Require Import VCPrelude.
Require Import Coq.Reals.Reals.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Local Open Scope sac.


Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_proof_common.

Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_analysis_goal.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_proof_automation.
Lemma proof_of_solver_analyze_entail_wit_11_2 : solver_analyze_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  intros.
  msat_analyze_resolve Mact phase Ccur clause_words2 is_learnt2 orderpos_ptr_clause activity_ptr_clause.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_11_pure : solver_analyze_partial_solve_wit_11_pure.
Proof.
  msat_analyze_reason_target_lit_bound.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_23_pure : solver_analyze_partial_solve_wit_23_pure.
Proof.
  msat_analyze_reason_target_lit_bound.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_25_pure : solver_analyze_partial_solve_wit_25_pure.
Proof.
  msat_analyze_reason_target_lit_bound.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_89_learnt_pure : solver_analyze_partial_solve_wit_89_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_analyze_learnt_offset_congruence.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_115_learnt_pure : solver_analyze_partial_solve_wit_115_learnt_pure.
Proof.  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Forall (lit_wf_c anz_n) clause_words2 ) as Hwf_words.
  pose proof (Forall_Znth_elim _ _ _ 0 (j - 0) Hwf_words ltac:(lia)) as Hlit.
  unfold lit_wf_c in Hlit.
  split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_168_pure : solver_analyze_partial_solve_wit_168_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact (analyze_minimize_loop_inv anz_n Mmin_done words_uip
    kept_done removed_done words_done T_done i j) as Hloop.
  unfold analyze_minimize_loop_inv in Hloop.
  destruct Hloop as (Hj & Hji & HiLen & Hlen & _).
  split_pures.
  all: dump_pre_spatial; lia.
Qed.


Lemma proof_of_solver_analyze_return_wit_2 : solver_analyze_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (analysis_core_equiv_base_completion__api_reentry
    M0 Mfinal PreH1) as Hreuse.
  unfold analysis_core_equiv in PreH1.
  unfold solver_analyze_post.
  Exists Mfinal words_final blevel.
  split_pure_spatial; [cancel; try reflexivity | split_pures; dump_pre_spatial; solve [auto | tauto | lia | int_auto] ..].
Qed.



(* Already provided by the generated auto proof.
Lemma proof_of_solver_analyze_safety_wit_34_learnt : solver_analyze_safety_wit_34_learnt.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_analyze_scan_count_bound.
Qed.
*)


Lemma proof_of_solver_analyze_safety_wit_35_learnt : solver_analyze_safety_wit_35_learnt.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_analyze_scan_count_bound.
Qed.


(* Retired VC; the current solver_analyze_safety_wit_58_learnt is in the generated auto proof.
Lemma proof_of_solver_analyze_safety_wit_58 : solver_analyze_safety_wit_58.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analyze_backward_scan_inv anz_n anz_F anz_A_arr K Mresolved anz_focus words_resolved cnt ind Sresolved
      Rresolved learnt_resolved ) as H_analyze_backward_scan_inv.
  assert (Hbounds : cnt - 1 <= INT_MAX /\ INT_MIN <= cnt - 1).
  { unfold analyze_backward_scan_inv in H_analyze_backward_scan_inv.
    destruct H_analyze_backward_scan_inv as
      (Hready & Hinv & Hcnt & Hcntpos & Hind & Hwords & Hroot & Hlits &
       Htags & Hperm & HrankS & HrankR & Hex).
    assert (Hnmax : 2 * anz_n <= INT_MAX).
    { destruct Hready as [M_ready_base_hyp [Hcancel Hready_rest]].
      destruct Hcancel as [Hweak Hcancel_rest].
      destruct Hweak as [Hcapacity Hcontext].
      destruct K as [A_inst | A_proc]; cbn in Hcontext.
      - pose proof (msw_shape Hcontext) as Hshape.
        pose proof (msw_size Hcontext) as Hsize.
        unfold solver_shape in Hshape.
        destruct Hshape as (_ & _ & Hliteral_bound & _).
        rewrite <- Hsize in Hliteral_bound. exact Hliteral_bound.
      - pose proof (msa_shape Hcontext) as Hshape.
        pose proof (msa_size Hcontext) as Hsize.
        unfold solver_shape in Hshape.
        destruct Hshape as (_ & _ & Hliteral_bound & _).
        rewrite <- Hsize in Hliteral_bound. exact Hliteral_bound. }
    destruct Hinv as (_ & Hnodup & HlevelsS & HassignedS & HlevelsR &
                      HrankOrder & HlevelsLearnt & HfalseLearnt).
    destruct Htags as (Htags_length & Htagged_nodup & Htagged_range &
                       Htag_values & Htag_exact).
    assert (Hanalysis_range :
      Forall (fun v => 0 <= v < anz_n) (analyze_tags Sresolved Rresolved learnt_resolved)).
    { rewrite Forall_forall in Htagged_range |- *.
      intros v Hv.
      apply Htagged_range.
      eapply Permutation_in.
      - apply Permutation_sym. exact Hperm.
      - exact Hv. }
    unfold analyze_tags in Hnodup, Hanalysis_range.
    assert (HnodupS : NoDup Sresolved).
    { eapply NoDup_app_remove_r. exact Hnodup. }
    assert (HrangeS : Forall (fun v => 0 <= v < anz_n) Sresolved).
    { rewrite Forall_app in Hanalysis_range.
      exact (proj1 Hanalysis_range). }
    assert (Hn : 0 <= anz_n) by lia.
    rewrite Forall_forall in HrangeS.
    pose proof (NoDup_Z_bounded_length Sresolved anz_n Hn HnodupS HrangeS) as HlenS.
    rewrite Zlength_correct in Hcnt.
    split; lia. }
  msat_manual_entailer_with ltac:(lia).
Qed.
*)


Lemma proof_of_solver_analyze_which_implies_wit_1 : solver_analyze_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_pre, solver_rep_levels_wl_at,
    solver_rep_analyze_at, solver_rep_at.
  Intros act asg opos rsn trl tgs.
  Exists rsn trl tgs.
  Exists act asg opos.
  unfold z_nil.
  split_pure_spatial.
  - msat_entailer_with ltac:(int_auto).
  - split_pures.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. unfold repeat_Z. tauto.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H0.
Qed.


Lemma proof_of_solver_analyze_which_implies_wit_14 : solver_analyze_which_implies_wit_14.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact ( is_tag c = msat_false ) as H_is_tag.
  bind_fact ( analyze_resolution_loop_inv anz_n anz_F anz_A_arr K Mact anz_focus phase c Ccur words cnt ind p ) as
    H_analyze_resolution_loop_inv.
  pose proof (analyze_resolution_real_clause_source__analyze
    anz_n anz_F anz_A_arr K Mact anz_focus phase c Ccur words cnt ind p
    H_analyze_resolution_loop_inv H_is_tag) as Hsource.
  destruct Hsource as
    [[Hbinary [HC [Hwf Hinitialized]]] | [co [Hbinary [Hin [HC Hwf]]]]].
  - subst c Ccur.
    rewrite (binary_scratch_initialized _ _ Hinitialized).
    unfold MiniSatClause.rep at 1.
    Exists activity_ptr_loop orderpos_ptr_loop false (ms_binary_lits Mact).
    unfold analysis_clause_remainder.
    Left. (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (int_auto)] ..]).
  - unfold msolver_db in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + apply in_split in Hin. destruct Hin as [pre [post Hprob]].
      rewrite Hprob.
      sep_apply (clause_db_rep_app_elim pre ((c, co) :: post)).
      rewrite clause_db_rep_cons.
      unfold MiniSatClause.rep at 1.
      Exists activity_ptr_loop orderpos_ptr_loop (co_learnt co) (co_lits co).
      unfold analysis_clause_remainder.
      Right. unfold clause_db_pair_remainder.
      Left. Exists co pre post. (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
      * cbn [fst snd msat_false].
        unfold msat_false.
        cancel.
    + apply in_split in Hin. destruct Hin as [pre [post Hlearnt]].
      rewrite Hlearnt.
      sep_apply (clause_db_rep_app_elim pre ((c, co) :: post)).
      rewrite clause_db_rep_cons.
      unfold MiniSatClause.rep at 1.
      Exists activity_ptr_loop orderpos_ptr_loop (co_learnt co) (co_lits co).
      unfold analysis_clause_remainder.
      Right. unfold clause_db_pair_remainder.
      Right. Exists co pre post. (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
      * cbn [fst snd msat_false].
        unfold msat_false.
        cancel.
Qed.


Lemma proof_of_solver_lit_removable_entail_wit_7 : solver_lit_removable_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace (j - 0) with j in * by lia.
  assert (Hstep : removable_rollback_inv lrm_n top (j + 1) (ms_tagged M0)
    (ms_tags M0) tags_now tagged_now
    (replace_Znth (Znth j tagged_now 0) 0 tags_rollback)).
  { eapply removable_rollback_step__lit_removable; eauto. }
  sep_apply (Veci.rep_ptr_intro &(s # struct "solver_t" ->ₛ "tagged") tagged tagged_now cap _ _ _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(vec_buf_solve)).
  sep_apply_l_atomic
    (CharArray.missing_i_merge_to_full tags_ptr
      (Znth j tagged_now 0) lrm_n 0 tags_rollback).
  { dump_pre_spatial. lia. }
  sep_apply_l_atomic
    (CharArray.full_to_seg tags_ptr lrm_n
      (replace_Znth (Znth j tagged_now 0) 0 tags_rollback)).
  destruct (Z_lt_ge_dec (j + 1) (Zlength tagged_now)) as [Hlt | Hge].
  - assert (Htagvar : 0 <= Znth (j + 1) tagged_now 0 < lrm_n).
    { assert (Hexact : analysis_tags_exact lrm_n tags_now tagged_now).
      { unfold removable_rollback_inv in Hstep. tauto. }
      unfold analysis_tags_exact in Hexact.
      destruct Hexact as [_ [_ [Hbounds _]]].
      eapply Forall_Znth_elim; [exact Hbounds | lia]. }
    Left. Exists (replace_Znth (Znth j tagged_now 0) 0 tags_rollback).
    msat_manual_entailer_with ltac:(lia).
  - assert (Hjle : j + 1 <= Zlength tagged_now).
    { unfold removable_rollback_inv in Hstep. tauto. }
    assert (Hjeq : j + 1 = Zlength tagged_now) by lia.
    Right. Exists (replace_Znth (Znth j tagged_now 0) 0 tags_rollback).
    msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_solver_lit_removable_entail_wit_13_4 : solver_lit_removable_entail_wit_13_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analysis_cancel_ready lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus ) as H_analysis_cancel_ready.
  bind_fact ( incl (v :: stack_scan) (map lit_var_c (mt_trail (ms_core M0))) ) as H_incl.
  bind_fact ( removable_reason_scan_inv lrm_n M0 l minl (ms_tagged M0) done_scan stack_scan tags_scan
    tagged_scan Cnext v c i ) as H_removable_reason_scan_inv.
  bind_fact ( Cnext = lits_denote clause_words ) as H_Cnext.
  assert (Hilen : i = Zlength Cnext) by
    (rewrite H_Cnext, lits_denote_length; lia).
  assert (Hfocus : removable_reason_focus lrm_n M0 v c Cnext) by
    (pose proof H_removable_reason_scan_inv as Hscan;
     unfold removable_reason_scan_inv in Hscan; tauto).
  assert (Hnotag : is_tag c = false) by
    (apply even_not_tag;
     assert (Heven : Z.even c = true) by
       (replace c with (2 * (Z.quot c 2));
        [rewrite Z.even_even; reflexivity |
         pose proof (Z.quot_rem c 2 ltac:(lia)); lia]);
     exact Heven).
  assert (Hhead : literal_var (Znth 0 Cnext (Pos 0)) = v) by
    (eapply real_reason_clause_head__lit_removable;
     [exact H_analysis_cancel_ready | exact Hfocus | exact Hnotag]).
  assert (Hloop_done :
    removable_dfs_loop_inv lrm_n M0 l minl (ms_tagged M0)
      tags_scan tagged_scan stack_scan (v :: done_scan)) by
    (eapply removable_reason_scan_finish__lit_removable;
     [exact H_removable_reason_scan_inv | exact Hilen | exact Hhead]).
  assert (Hstack_incl :
    incl stack_scan (map lit_var_c (mt_trail (ms_core M0)))) by
    (intros x Hx; apply H_incl; right; exact Hx).
  sep_apply clause_db_pair_refold__lit_removable.
  Exists tags_scan tagged_scan stack_scan (v :: done_scan). msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_lit_removable_partial_solve_wit_65_pure : solver_lit_removable_partial_solve_wit_65_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (j - 0) with j by lia.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_lit_removable_return_wit_1 : solver_lit_removable_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analysis_cancel_ready lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus ) as H_analysis_cancel_ready.
  assert (Hstack_nil : stack_now = (@nil Z)).
  {
    destruct stack_now as [| stack_head stack_tail].
    - reflexivity.
    - rewrite Zlength_cons in *.
      pose proof (Zlength_nonneg stack_tail).
      lia.
  }
  sep_apply
    (solver_removable_frame_lengths_keep__lit_removable
      s M0 trail_ptr lrm_wl);
    Intros_p Hframe_lengths;
    destruct Hframe_lengths as
      (Hactivity_len & Horder_len & Hstats_len).
  prop_apply_p (CharArray.seg_Zlength tags_ptr 0 lrm_n tags_now);
    Intros_p Htags_len.
  match goal with
  | Hentry : analysis_tags_exact _ (ms_tags _) _ |- _ =>
      pose proof Hentry as Hentry_shape;
      unfold analysis_tags_exact in Hentry_shape;
      destruct Hentry_shape as [Hentry_len _]
  end.
  pose proof (analysis_cancel_ready_size__lit_removable
    _ _ _ _ _ _ H_analysis_cancel_ready) as Hnsize.
  assert (Horder_shape :
    Zlength (ms_orderpos M0) = ms_size M0) by lia.
  assert (Hactivity_shape :
    Zlength (ms_activity M0) = ms_size M0) by lia.
  assert (Htags_shape : Zlength (ms_tags M0) = ms_size M0) by lia.
  assert (Hstats_shape : Zlength (ms_stats M0) = 11) by lia.
  pose proof (analysis_cancel_ready_shape__lit_removable
    _ _ _ _ _ _ H_analysis_cancel_ready Horder_shape Hactivity_shape
    Htags_shape Hstats_shape) as Hshape.
  pose proof (solver_shape_scratch_update__lit_removable
    M0 tags_now tagged_now stack_now
    Hshape ltac:(lia)) as Hshapeout.
  sep_apply (Veci.rep_ptr_rep &(s # struct "solver_t" ->ₛ "stack") p stack_now).
  sep_apply
    (solver_removable_scratch_refold_general__lit_removable
      s M0 lrm_n reasons_ptr levels_ptr trail_ptr tags_ptr
      tags_now tagged_now stack_now
      lrm_wl Hnsize Hshapeout).
  match goal with
  | Hinv : removable_dfs_loop_inv ?lrm_n ?M0 _ _ (ms_tagged ?M0) _ _ _ _ |- _ =>
      pose proof Hinv as Hcomplete_inv
  end.
  rewrite Hstack_nil in Hcomplete_inv.
  pose proof
    (removable_dfs_complete_post__lit_removable _ _ _ _ _ _ _ _ Hcomplete_inv)
    as (fresh & Htagged_fresh & Htags_exact_out &
        Hremovable & Hassigned_out).
  bind_fact (msolver_seed_shadow M0) as Hseed.
  msat_removable_scratch_carry
    (msolver_scratch_update M0 tags_now tagged_now stack_now)
    H_analysis_cancel_ready Hseed as Hreadyout Hseedout Hequivout.
  pose proof
    (removable_success_post_pure__lit_removable
      lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus tags_now tagged_now
      stack_now l fresh Hreadyout Hseedout Hequivout
      Hstack_nil Htagged_fresh Htags_exact_out
      Hremovable Hassigned_out) as Hpostpure.
  unfold solver_lit_removable_post.
  Exists (msolver_scratch_update M0 tags_now tagged_now stack_now).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. exact Hpostpure.
Qed.



(* Already provided by the generated auto proof.
Lemma proof_of_solver_lit_removable_safety_wit_34 : solver_lit_removable_safety_wit_34.
Proof.  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : clause_hdr_word _ _ <= _ |- _ => unfold clause_hdr_word in H
  end.
  apply _derivable1_andp_intros.
  all: dump_pre_spatial.
  all: destruct is_learnt_now; lia.
Qed.
*)


Lemma proof_of_solver_lit_removable_which_implies_wit_1 : solver_lit_removable_which_implies_wit_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
match goal with Hready : analysis_cancel_ready lrm_n lrm_F lrm_A_arr lrm_K ?md lrm_focus, Hreason : Znth (lit_var_c l) (ms_reason_words ?md) 0 <> 0 |- _ =>
 destruct (analysis_cancel_ready_reason_target__lit_removable lrm_n lrm_F lrm_A_arr lrm_K md lrm_focus (lit_var_c l) Hready ltac:(lia) Hreason) as [Croot Htarget];
 destruct (analysis_cancel_ready_reason_core lrm_n lrm_F lrm_A_arr lrm_K md lrm_focus Hready) as [Hsize _]
end. Exists Croot. unfold solver_reason_levels_frame_at. subst lrm_n. msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_lit_removable_which_implies_wit_17 : solver_lit_removable_which_implies_wit_17.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( analysis_cancel_ready lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus ) as H_analysis_cancel_ready.
  bind_fact ( analysis_tags_exact lrm_n tags_scan tagged_scan ) as H_analysis_tags_exact.
  bind_fact ( 0 <= v ) as H_v.
  bind_fact ( v < lrm_n ) as H_v_2.
  bind_fact ( Znth v tags_scan 0 = 0 ) as H_Znth.
  bind_fact ( Znth v (ms_reason_words M0) 0 <> 0 ) as H_Znth_2.
  destruct
    (analysis_cancel_ready_reason_target__lit_removable
      lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus v H_analysis_cancel_ready (conj H_v H_v_2) H_Znth_2)
    as [Cpush Htarget].
  pose proof
    (analysis_tags_exact_untagged_strict__lit_removable
      lrm_n tags_scan tagged_scan v H_analysis_tags_exact (conj H_v H_v_2) H_Znth)
    as Hstrict.
  Exists Cpush.
  msat_manual_entailer_with ltac:(lia).
Qed.


