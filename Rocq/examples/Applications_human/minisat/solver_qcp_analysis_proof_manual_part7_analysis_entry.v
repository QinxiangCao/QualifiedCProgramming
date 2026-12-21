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
Set Default Goal Selector "!".
Lemma proof_of_solver_analyze_entail_wit_2 : solver_analyze_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analysis_cancel_ready anz_n anz_F anz_A_arr K M0 anz_focus ) as H_analysis_cancel_ready.
  bind_fact ( propagation_conflict_cert anz_n anz_F M0 C ) as H_propagation_conflict_cert.
  bind_fact ( conflict_ptr_denotes M0 c C ) as H_conflict_ptr_denotes.
  bind_fact ( ms_root_level M0 < Zlength (mt_lim (ms_core M0)) ) as H_ms_root_level.
  bind_fact ( ms_tags M0 = repeat_Z 0 anz_n ) as H_ms_tags.
  bind_fact ( ms_tagged M0 = nil ) as H_ms_tagged.
  bind_fact ( msolver_seed_shadow M0 ) as H_msolver_seed_shadow.
  bind_fact ( 2 * anz_n <= INT_MAX ) as H_two_n_le_int_max.
  destruct (msat_analyze_cancel_ready_core anz_n anz_F anz_A_arr K M0 anz_focus
    H_analysis_cancel_ready)
    as (Htrail & Hlim & Hroot_nonnegative & Htrail_length & Hbinary_nonzero & Hdb
        & Hshape_from_lengths).
  assert (Hlim_positive : 0 < Zlength (mt_lim (ms_core M0))) by lia.
  assert (Hlim_index : 0 <= 0 < Zlength (mt_lim (ms_core M0))) by lia.
  pose proof (Forall_Znth_elim _ _ _ 0 0
    (mtw_lim_range Htrail) Hlim_index) as Hfirst_boundary.
  destruct Hfirst_boundary as [Hboundary_nonnegative Htrail_positive].
  rewrite Htrail_length in Htrail_positive.
  assert (Hqtail_positive : 0 < ms_qtail M0) by lia.
  assert (Hn_positive : 0 < anz_n) by lia.
  assert (Htags : analysis_tags_exact anz_n (ms_tags M0) (ms_tagged M0)).
  {
    unfold analysis_tags_exact.
    rewrite H_ms_tags, H_ms_tagged.
    unfold repeat_Z.
    repeat split.
    - rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity.
    - constructor.
    - constructor.
    - induction (Z.to_nat anz_n) as [| k IH]; simpl.
      + constructor.
      + constructor; [tauto | exact IH].
    - intro Hz. rewrite Znth_repeat in Hz. lia.
    - intro Hin. contradiction.
  }
  assert (Hloop :
    analyze_resolution_loop_inv anz_n anz_F anz_A_arr K M0 anz_focus AnalyzeInitial
      c C ((-2) :: nil) 0 (ms_qtail M0 - 1) (-2)).
  {
    unfold analyze_resolution_loop_inv.
    split; [exact H_analysis_cancel_ready |].
    split; [lia |].
    split; [cbn; lia |].
    split; [exact H_ms_root_level |].
    split; [exact Htags |].
    cbn.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [lia |].
    split; [exact H_propagation_conflict_cert |].
    split; [exact H_conflict_ptr_denotes |].
    split; [exact H_ms_tagged |].
    cbn [lits_denote]. reflexivity.
  }
  assert (Hconflict_nonzero : c <> 0).
  {
    unfold conflict_ptr_denotes in H_conflict_ptr_denotes.
    destruct H_conflict_ptr_denotes as [[Hptr [_ _]] | [co [_ [Hin _]]]].
    - rewrite Hptr. exact Hbinary_nonzero.
    - pose proof (db_wf_ptr_pos anz_n (msolver_db M0) c co Hdb Hin).
      lia.
  }
  assert (Hcore_refl : analysis_core_equiv M0 M0).
  { unfold analysis_core_equiv. repeat split; reflexivity. }
  pose proof (analysis_cancel_ready_reason_core
    anz_n anz_F anz_A_arr K M0 anz_focus H_analysis_cancel_ready) as Hreason_core.
  destruct Hreason_core as [Hn_size _].
  Exists M0 AnalyzeInitial C ((-2) :: nil).
  (* The loop enters with the literal one-element learnt vector; spell it
     the way the postcondition does, so the terminal cancel is syntactic. *)
  assert (Hwords_lit : z_nil +:: (-2) = (-2) :: nil) by reflexivity.
  rewrite Hwords_lit.
  (* Discharge the six pure conjuncts against hypotheses already in scope,
     so that the [ms_size] rewrite below cannot disturb them and what is left
     is the bare spatial closure. *)
  split_pure_spatial;
    [ idtac
    | split_pures; dump_pre_spatial;
      first [ exact Hcore_refl | exact H_msolver_seed_shadow | exact Hconflict_nonzero
            | exact Hloop | exact H_ms_root_level | exact H_two_n_le_int_max ] .. ].
  rewrite Hn_size.
  prop_apply_p (solver_analyze_frame_stats_len s M0 anz_wl).
  Intros_p Hstats_shape.
  prop_apply_p (DoubleArray.seg_Zlength activity_ptr 0
    (ms_size M0) (ms_activity M0)).
  Intros_p Hactivity_len.
  prop_apply_p (IntArray.seg_Zlength orderpos_ptr 0
    (ms_size M0) (ms_orderpos M0)).
  Intros_p Horder_len.
  prop_apply_p (CharArray.seg_Zlength tags_ptr 0
    (ms_size M0) (ms_tags M0)).
  Intros_p Htags_len.
  assert (Hactivity_shape :
    Zlength (ms_activity M0) = ms_size M0) by lia.
  assert (Horder_shape :
    Zlength (ms_orderpos M0) = ms_size M0) by lia.
  assert (Htags_shape :
    Zlength (ms_tags M0) = ms_size M0) by lia.
  assert (Hshape : solver_shape M0)
    by (apply Hshape_from_lengths; assumption).
  unfold solver_analyze_inert_at.
  Intros.
  sep_apply (analyze_frame_join s M0 anz_wl).
  Intros asg.
  unfold solver_rep_analyze_at, solver_rep_at.
  Exists activity_ptr asg orderpos_ptr.
  unfold solver_nonlevel_rep_at, solver_nonlevel_rep_nostats_at, solver_levels_slice_at,
    solver_trail_array_rep.
  unfold msat_false.
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_solver_analyze_entail_wit_7_3 : solver_analyze_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at in *.
  bind_fact ( Znth (retval_6 - 0) (mt_levels (ms_core Mcur)) 0 <= 0 ) as H_Znth.
  bind_fact ( retval_6 = lit_var_c (tag_lit c) ) as H_retval_6.
  bind_fact ( analysis_cancel_ready anz_n anz_F anz_A_arr K Mcur anz_focus ) as H_analysis_cancel_ready.
  bind_fact ( level_of (msolver_view anz_n Mcur) (lit_var_c (tag_lit c)) = Some (current_level (msolver_view anz_n
      Mcur)) ) as H_level_of.
  bind_fact ( solver_shape Mcur ) as H_solver_shape.
  pose proof H_analysis_cancel_ready as Hready_copy.
  unfold analysis_cancel_ready in Hready_copy.
  destruct Hready_copy as
    (Mentry & Hcancel & Hequiv & Hheapwf & Hcovers & Hearliest &
     Hfocuslev & Hclainc).
  unfold propagation_cancel_ready in Hcancel.
  destruct Hcancel as
    (Hweak & Hprop & Hfocuswf & Hprocessed & Hentryfocus & Hfrontier &
     Hentryheap & Hentrycovers & Hentryearliest).
  unfold solver_propagation_weak in Hweak.
  destruct Hweak as (Hcaproot & Hweak).
  assert (Htrailwf_entry : mtrail_wf anz_n (ms_core Mentry)).
  {
    destruct K as [A_inst | A_proc]; cbn in Hweak.
    - exact (msw_trail_wf Hweak).
    - exact (msa_trail_wf Hweak).
  }
  pose proof Hequiv as Hequiv_fields.
  unfold analysis_core_equiv in Hequiv_fields.
  destruct Hequiv_fields as
    (Esize & Ecap & Eqtail & Ecore & Eroot & Ewords & Ereason & Eprob &
     Elearnt & Erest).
  assert (Htrailwf : mtrail_wf anz_n (ms_core Mcur)).
  { rewrite Ecore. exact Htrailwf_entry. }
  assert (Hcell :
    Znth (lit_var_c (tag_lit c)) (mt_levels (ms_core Mcur)) 0 =
    Zlength (mt_lim (ms_core Mcur))).
  {
    change
      (option_map
         (fun k => level_of_index (ms_core Mcur) (Z.of_nat k))
         (trail_pos (ms_core Mcur) (lit_var_c (tag_lit c))) =
       Some (Zlength (mt_lim (ms_core Mcur)))) in H_level_of.
    destruct (trail_pos (ms_core Mcur) (lit_var_c (tag_lit c)))
      as [k|] eqn:Hpos; cbn in H_level_of; try discriminate.
    assert (Hlevel :
      level_of_index (ms_core Mcur) (Z.of_nat k) =
      Zlength (mt_lim (ms_core Mcur))) by congruence.
    pose proof (trail_pos_bound
      (ms_core Mcur) (lit_var_c (tag_lit c)) k Hpos) as Hbound.
    pose proof (mtw_levels_agree Htrailwf (Z.of_nat k)) as Hagree.
    rewrite (trail_pos_var
      (ms_core Mcur) (lit_var_c (tag_lit c)) k Hpos) in Hagree.
    rewrite Hlevel in Hagree.
    apply Hagree. lia.
  }
  assert (Hroot_nonneg : 0 <= ms_root_level Mcur).
  { unfold solver_shape in H_solver_shape. tauto. }
  rewrite H_retval_6 in H_Znth.
  replace (lit_var_c (tag_lit c) - 0) with (lit_var_c (tag_lit c))
    in H_Znth by lia.
  lia.
Qed.


Lemma proof_of_solver_analyze_entail_wit_33_split_goal_1 : solver_analyze_entail_wit_33_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval_3.
  replace (1 - 0) with 1 in * by lia.
  replace (lit_var_c (Znth 1 words_compact 0) - 0)
    with (lit_var_c (Znth 1 words_compact 0)) by lia.
  unfold analyze_max_loop_inv.
  split; [lia | ].
  split; [lia | ].
  split; [exact PreH6 | ].
  split; [reflexivity | ].
  intros k Hk.
  assert (k = 1).
  { lia. }
  subst k. lia.
Qed.



Lemma proof_of_solver_analyze_entail_wit_33 : solver_analyze_entail_wit_33.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_solver_analyze_entail_wit_33_split_goal_1
    anz_n anz_F anz_A_arr K M0 anz_focus C Mresolution Mmin_done Mstats
    words_compact tags_now tags_final tagged_list Mclear i lits retval retval_2
    cap retval_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
    PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
    PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
    PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36).
Qed.



Lemma proof_of_solver_analyze_partial_solve_wit_10_pure : solver_analyze_partial_solve_wit_10_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_analyze_open_at in *.
  bind_fact ( analyze_resolution_loop_inv anz_n anz_F anz_A_arr K Mcur anz_focus phase c Ccur words cnt ind p ) as
    H_analyze_resolution_loop_inv.
  split_pures.
  all: dump_pre_spatial.
  all: try assumption.
  all: try reflexivity.
  all: exact (proj1 H_analyze_resolution_loop_inv).
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_20_pure : solver_analyze_partial_solve_wit_20_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  split_pures;
    dump_pre_spatial; congruence.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_111_learnt_pure : solver_analyze_partial_solve_wit_111_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mscan anz_focus phase Ccur j ind S0 R2 learnt0 x
    Sscan Rscan learnt_scan words_scan cnt ) as H_analyze_clause_scan_inv.
  unfold analyze_clause_scan_inv in H_analyze_clause_scan_inv.
  destruct H_analyze_clause_scan_inv as [Hready _].
  unfold analysis_cancel_ready in Hready.
  destruct Hready as [Mready [_ [_ [Hheap _]]]].
  prop_apply_p (DoubleArray.seg_Zlength activity_ptr_scan 0 anz_n
    (ms_activity Mscan)).
  Intros.
  repeat lazymatch goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end;
  apply dump_spatial_left.
  all: first [ exact Hheap | lia ].
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_114_learnt_pure : solver_analyze_partial_solve_wit_114_learnt_pure.
Proof.  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HF : Forall (lit_wf_c anz_n) clause_words2 |- _ =>
      pose proof (Forall_Znth_elim _ _ _ 0 j HF ltac:(lia)) as Hlit
  end.
  unfold lit_wf_c in Hlit.
  subst j.
  repeat apply _derivable1_andp_intros; dump_pre_spatial; rewrite ?Z.sub_0_r; lia.
Qed.


Lemma proof_of_solver_analyze_return_wit_1 : solver_analyze_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (analysis_core_equiv_base_completion__api_reentry
    M0 Mfinal PreH1) as Hbase_reuse.
  unfold solver_analyze_post.
  unfold analysis_core_equiv in PreH1.
  Exists Mfinal words_final blevel.
  split_pure_spatial;
    [ cancel; cancel (Veci.rep learnt words_final);
      cancel (solver_rep_levels_wl_at s Mfinal anz_wl levels_ptr)
    | split_pures; dump_pre_spatial; solve [auto | int_auto | tauto] .. ].
Qed.



Lemma proof_of_solver_analyze_safety_wit_41_learnt : solver_analyze_safety_wit_41_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH13 as Hscan.
  unfold analyze_clause_scan_inv in Hscan.
  destruct Hscan as (_ & _ & _ & _ & _ & _ & _ & Hcnt & _ & _ & _ & Hperm & _).
  pose proof (Zlength_perm_eq Z _ _ Hperm) as Hlen.
  unfold analyze_tags in Hlen.
  rewrite !Zlength_app in Hlen.
  pose proof (Zlength_nonneg Sscan).
  pose proof (Zlength_nonneg Rscan).
  pose proof (Zlength_nonneg (map literal_var learnt_scan)).
  split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_solver_analyze_which_implies_wit_13 : solver_analyze_which_implies_wit_13.
Proof.
  LLM_pre_process ltac:(lia).
  msat_analyze_focus_clause_db c Mcur ( Intros_p Hb; destruct Hb as [Hc [Htag [Hlits Hinitialized]]];
    subst c is_learnt_now clause_words;
    rewrite (binary_scratch_initialized _ _ Hinitialized); unfold MiniSatClause.rep;
    split_pure_spatial;
    [ cancel (clause_db_rep (ms_prob Mcur)); cancel
    | split; [ apply Zlength_nonneg | split; [ lia | msat_analyze_clause_ptr_even ] ] ] ).
Qed.


Lemma proof_of_solver_analyze_which_implies_wit_23 : solver_analyze_which_implies_wit_23.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Forall_Znth_elim
    _ _ words_uip 0 i PreH1 ltac:(lia)) as Hwf.
  replace (i - 0) with i by lia.
  pose proof (lit_var_c_in_range anz_n _ Hwf) as Hrange.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_lit_removable_partial_solve_wit_4_pure : solver_lit_removable_partial_solve_wit_4_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_lit_var_parity_bounds l.
Qed.


Lemma proof_of_solver_lit_removable_partial_solve_wit_7_pure : solver_lit_removable_partial_solve_wit_7_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_lit_var_parity_bounds l.
Qed.


Lemma proof_of_solver_lit_removable_partial_solve_wit_69_pure : solver_lit_removable_partial_solve_wit_69_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  msat_lit_removable_lits_pointer_even lrm_n M0 c is_learnt_now clause_words.
Qed.


Lemma proof_of_solver_lit_removable_return_wit_3 : solver_lit_removable_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (Veci.rep_ptr_open
    &(s # struct "solver_t" ->ₛ "tagged") tagged (sublist 0 top tagged_now)).
  Intros tagged_cap_rb.
  pose proof (Zlength_nonneg tagged_now) as H_Zlength.
  bind_fact ( analysis_cancel_ready lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus ) as H_analysis_cancel_ready.
  sep_apply
    (solver_removable_frame_lengths_keep__lit_removable
      s M0 trail_ptr lrm_wl);
    Intros_p Hframe_lengths;
    destruct Hframe_lengths as
      (Hactivity_len & Horder_len & Hstats_len).
  prop_apply_p (CharArray.seg_Zlength tags_ptr 0 lrm_n tags_rollback);
    Intros_p Htags_len.
  try match goal with
       | Hinv : removable_rollback_inv _ _ _ _ _ _ _ _ ,
         Hj : _ = Zlength _ |- _ =>
           pose proof Hinv as Hinv_bounds;
           unfold removable_rollback_inv in Hinv_bounds;
           destruct Hinv_bounds as
             (Htop_nonneg & Htop_j & Hj_tagged & Htop_base & _);
           pose proof (removable_rollback_restore__lit_removable
             _ _ _ _ _ _ _ _ Hinv Hj) as [Htags Hbase]
       end.
  subst tags_rollback.
  rewrite Hbase in *.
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
  subst lrm_n.
  sep_apply (solver_removable_scratch_refold_return3__lit_removable
    s M0 reasons_ptr levels_ptr trail_ptr tags_ptr tagged
    tagged_cap_rb stack_after lrm_wl Hshape).
  bind_fact (msolver_seed_shadow M0) as Hseed.
  msat_removable_scratch_carry
    (msolver_scratch_update M0 (ms_tags M0) (ms_tagged M0) stack_after)
    H_analysis_cancel_ready Hseed as Hreadyout Hseedout Hequivout.
  pose proof
    (removable_failure_post_pure__lit_removable
      (ms_size M0) lrm_F lrm_A_arr lrm_K M0 lrm_focus (ms_tags M0) (ms_tagged M0)
      stack_after Hreadyout Hseedout Hequivout
      eq_refl eq_refl) as Hpostpure.
  unfold solver_lit_removable_post.
  Exists (msolver_scratch_update M0 (ms_tags M0) (ms_tagged M0) stack_after).
  msat_manual_entailer_with ltac:(lia).
Qed.



(* Already provided by the generated auto proof.
Lemma proof_of_solver_lit_removable_safety_wit_35 : solver_lit_removable_safety_wit_35.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold clause_hdr_word in PreH11.
  split_pures; dump_pre_spatial; destruct is_learnt_now; lia.
Qed.
*)


