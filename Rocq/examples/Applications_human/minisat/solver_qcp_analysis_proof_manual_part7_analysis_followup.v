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
Lemma proof_of_solver_analyze_entail_wit_8_learnt : solver_analyze_entail_wit_8_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  bind_fact ( msat_fp32_nonnegative cla_inc1 ) as H_msat_fp32_nonnegative.
  bind_fact ( analyze_resolution_loop_inv anz_n anz_F anz_A_arr K Mcur anz_focus phase c Ccur words cnt ind p ) as
      H_analyze_resolution_loop_inv.
  bind_fact ( msolver_seed_shadow Mcur ) as H_msolver_seed_shadow.
  set (Mact := msolver_with_cla_inc_stats Mcur cla_inc1 (ms_stats Mcur)).
  assert (Hcore : analysis_core_equiv Mcur Mact).
  { subst Mact. unfold analysis_core_equiv, msolver_with_cla_inc_stats.
    cbn. repeat split; reflexivity. }
  assert (Hcore0 : analysis_core_equiv M0 Mact).
  { subst Mact. unfold analysis_core_equiv, msolver_with_cla_inc_stats in *.
    cbn in *. tauto. }
  assert (Hseed : msolver_seed_shadow Mact).
  { subst Mact. unfold msolver_with_cla_inc_stats. cbn. exact H_msolver_seed_shadow. }
  assert (Hframe_act :
    solver_analyze_frame s Mact anz_wl = solver_analyze_frame s Mcur anz_wl).
  { subst Mact.
    unfold solver_analyze_frame, solver_analyze_frame_cells, msolver_with_cla_inc_stats.
    cbn. reflexivity. }
  assert (Hinert_act :
    solver_analyze_inert_at s Mact anz_n activity_ptr_loop orderpos_ptr_loop
      reasons_loop levels_ptr trail_loop tags_loop
    = solver_analyze_inert_at s Mcur anz_n activity_ptr_loop orderpos_ptr_loop
      reasons_loop levels_ptr trail_loop tags_loop).
  { subst Mact. apply solver_analyze_inert_at_cla_inc. }
  assert (Hloop :
    analyze_resolution_loop_inv anz_n anz_F anz_A_arr K Mact anz_focus phase c Ccur
      words cnt ind p).
  { pose proof H_analyze_resolution_loop_inv as Hloop0.
    unfold analyze_resolution_loop_inv in Hloop0.
    destruct Hloop0 as
      (Hready & Hind & Hwords & Hroot & Htags & Hphase).
    assert (Hready_act : analysis_cancel_ready anz_n anz_F anz_A_arr K Mact anz_focus).
    { destruct Hready as
        (Mentry & Hcancel & Hequiv & Hheap & Hcovers & Hreason & Hfocus & Hcla).
      exists Mentry.
      split. { exact Hcancel. }
      split.
      - subst Mact.
        cbn [msolver_with_cla_inc_stats]. exact Hequiv.
      - split.
        + subst Mact. cbn. exact Hheap.
        + split.
          * subst Mact. cbn. exact Hcovers.
          * split.
            -- subst Mact. cbn. exact Hreason.
            -- split.
               ++ subst Mact. cbn. exact Hfocus.
               ++ subst Mact. cbn. exact H_msat_fp32_nonnegative. }
    unfold analyze_resolution_loop_inv.
    split. { exact Hready_act. }
    split. { subst Mact. cbn. exact Hind. }
    split. { subst Mact. cbn. exact Hwords. }
    split. { subst Mact. cbn. exact Hroot. }
    split. { subst Mact. cbn. exact Htags. }
    subst Mact. cbn. exact Hphase. }
  Exists Mact.
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
  rewrite Hframe_act, Hinert_act.
  subst Mact.
  unfold msolver_with_cla_inc_stats.
  cbn [ms_qtail ms_cap ms_activity ms_orderpos ms_reason_words ms_core ms_tags ms_order ms_stack ms_tagged ms_var_inc ms_cla_inc ms_learnt ms_prob ms_binary ms_binary_lits ms_stats].
  cancel.
Qed.


Lemma proof_of_solver_analyze_entail_wit_9 : solver_analyze_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_analyze_open_at in *.
  Exists Mcur.
  split_pure_spatial.
  - cancel (clause_db_rep (ms_prob Mcur)).
    cancel.
  - split_pures; dump_pre_spatial; solve [auto | lia | unfold analysis_core_equiv; repeat split; reflexivity].
Qed.


Lemma proof_of_solver_analyze_entail_wit_10_2_learnt : solver_analyze_entail_wit_10_2_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  intros.
  msat_analyze_resolve Mact phase Ccur clause_words2 is_learnt2 orderpos_ptr_clause activity_ptr_clause.
Qed.


Lemma proof_of_solver_analyze_entail_wit_11_1 : solver_analyze_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_analyze_open_at in *.
  msat_analyze_scan_entry Mact phase Ccur clause_words2 is_learnt2 orderpos_ptr_clause activity_ptr_clause.
Qed.


Lemma proof_of_solver_analyze_entail_wit_12_2_learnt : solver_analyze_entail_wit_12_2_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  intros.
  bind_fact ( Znth (retval_9 - 0) (mt_levels (ms_core Mscan)) 0 = retval_10 ) as H_Znth.
  bind_fact ( retval_10 = Zlength (mt_lim (ms_core Mscan)) ) as H_retval_11.
  bind_fact ( retval_9 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_10.
  bind_fact ( order_heap_wf anz_n heap1 orderpos1 ) as H_order_heap_wf.
  bind_fact ( forall u_2 : Z, 0 <= u_2 < anz_n -> Znth u_2 orderpos1 (-1) = -1 -> Znth u_2 (ms_orderpos Mscan) (-1)
      = -1 ) as H_u_2.
  bind_fact ( retval_7 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_7.
  bind_fact ( retval_6 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_6.
  bind_fact ( analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mscan anz_focus phase Ccur j ind S0 R2
      learnt0 x Sscan Rscan learnt_scan words_scan cnt ) as H_analyze_clause_scan_inv.
  bind_fact ( 0 <= j ) as H_j.
  bind_fact ( j < Zlength clause_words2 ) as H_j_2.
  bind_fact ( analysis_core_equiv Mact Mscan ) as H_analysis_core_equiv.
  bind_fact ( analysis_core_equiv M0 Mscan ) as H_analysis_core_equiv_2.
  bind_fact ( msolver_seed_shadow Mscan ) as H_msolver_seed_shadow.
  bind_fact ( phase = AnalyzeInitial ) as H_phase.
  bind_fact ( Ccur = lits_denote clause_words2 ) as H_Ccur.
  Left.
  set (v := lit_var_c (Znth (j - 0) clause_words2 0)).
  set (Mnext := analyze_tag_step_msolver Mscan
    (replace_Znth v 1 (ms_tags Mscan))
    (ms_tagged Mscan ++ (v :: nil)) activity1 orderpos1 heap1 var_inc1).
  destruct (ms_analyze_scan_inv_pack H_analyze_clause_scan_inv)
    as (Hreadyold & Htagsold & Hpermold & Hcntold & _).
  assert (HSold : Sscan = analyze_start_S (msolver_view anz_n Mact)
      (sublist 0 j Ccur)).
  { msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase. }
  assert (HLold : learnt_scan = analyze_start_learnt (msolver_view anz_n Mact)
      (sublist 0 j Ccur)).
  { msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase. }
  assert (Hreadynew : analysis_cancel_ready anz_n anz_F anz_A_arr K Mnext anz_focus).
  { unfold Mnext.
    apply ms_analyze_tag_step_cancel_ready.
    - exact Hreadyold.
    - exact H_order_heap_wf.
    - exact H_u_2. }
  assert (Htagsnew : analysis_tags_exact anz_n (replace_Znth v 1 (ms_tags Mscan))
      (ms_tagged Mscan ++ (v :: nil))).
  { apply ms_analysis_tags_exact_snoc.
    - exact Htagsold.
    - unfold v; lia.
    - unfold v in *; lia. }
  assert (Hpermnew : Permutation (ms_tagged Mscan ++ (v :: nil))
      (analyze_tags (Sscan ++ (v :: nil)) Rscan learnt_scan)).
  { apply ms_analyze_tags_perm_snoc_s. exact Hpermold. }
  assert (Hcert : propagation_conflict_cert anz_n anz_F Mact Ccur).
  { msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase. }
  assert (EscanCore : ms_core Mscan = ms_core Mact).
  { unfold analysis_core_equiv in H_analysis_core_equiv.
    destruct H_analysis_core_equiv as [_ [_ [_ [EcoreEq _]]]]. exact EcoreEq. }
  assert (Htrailwf : mtrail_wf anz_n (ms_core Mscan)).
  { eapply analysis_cancel_ready_trail_wf__analyze; eassumption. }
  set (q := Znth j clause_words2 0).
  assert (HqC : In (lit_denote q) Ccur).
  { rewrite H_Ccur. apply lits_denote_in. unfold q.
    apply Znth_In. split.
    - exact H_j.
    - exact H_j_2. }
  destruct Hcert as [_ [Hfalse [_ [_ _]]]].
  destruct (eval_partial_false_shape _ _
    (Hfalse (lit_denote q) HqC)) as [b [Hass _]].
  assert (Eqv : literal_var (lit_denote q) = v).
  { rewrite lit_var_c_denote. unfold q, v.
    replace (j - 0) with j by lia. reflexivity. }
  assert (Hmt : mt_pv (ms_core Mscan) v = Some b).
  { rewrite mt_pv_nonneg by (unfold v; lia).
    rewrite EscanCore. rewrite Eqv in Hass. exact Hass. }
  destruct (trail_pos (ms_core Mscan) v) as [rq|] eqn:Hrank.
  2: { pose proof (proj2 (view_unassigned_iff anz_n (ms_core Mscan) v Htrailwf)
         Hrank) as Hnone.
       rewrite Hmt in Hnone. discriminate. }
  assert (Hrqb : Z.of_nat rq < Zlength (mt_trail (ms_core Mscan))).
  { apply (trail_pos_bound (ms_core Mscan) v rq Hrank). }
  pose proof (mtw_levels_agree Htrailwf (Z.of_nat rq) ltac:(lia)) as Hagree.
  rewrite (trail_pos_var (ms_core Mscan) v rq Hrank) in Hagree.
  assert (Hdqcur : level_of_index (ms_core Mscan) (Z.of_nat rq) =
      Zlength (mt_lim (ms_core Mscan))).
  { fold v in H_retval_10. rewrite H_retval_10, H_retval_11 in H_Znth.
    replace (v - 0) with v in H_Znth by lia. lia. }
  assert (Hat : at_current_level_b (msolver_view anz_n Mact) (lit_denote q) = true).
  { apply (proj2 (at_current_level_b_true_iff _ _)).
    rewrite Eqv.
    unfold msolver_view, view_of. cbn [level_of current_level].
    rewrite <- EscanCore.
    rewrite Hrank. cbn. f_equal. exact Hdqcur. }
  assert (Hbelow : below_current_b (msolver_view anz_n Mact) (lit_denote q) = false).
  { unfold below_current_b.
    rewrite Eqv.
    unfold msolver_view, view_of. cbn [level_of current_level].
    rewrite <- EscanCore.
    rewrite Hrank. cbn. rewrite Hdqcur, Z.ltb_irrefl, Bool.andb_false_r.
    reflexivity. }
  msat_analyze_start_step_tag q v anz_n Mact Ccur j clause_words2
    Sscan learnt_scan H_Ccur H_j_2 HSold HLold Hat Hbelow Eqv.
  assert (Hinv : analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mnext anz_focus phase Ccur
      (j + 1) ind S0 R2 learnt0 x
      (Sscan ++ (v :: nil)) Rscan learnt_scan words_scan (cnt + 1)).
  { msat_analyze_scan_inv_tag Mnext phase H_Ccur HSnext HLnext. }
  msat_analyze_tag_step_carry Mnext Mact M0 H_analysis_core_equiv
    H_analysis_core_equiv_2 H_msolver_seed_shadow.
  Exists Mnext S0 R2 learnt0 x (Sscan ++ (v :: nil)) Rscan learnt_scan words_scan activity_ptr_scan orderpos_ptr_scan.
  split_pure_spatial.
  - msat_analyze_tag_step_frame Mnext Mscan v activity1 orderpos1
      heap1 var_inc1 c is_learnt2 clause_words2.
    msat_cancel_sound.
    fold v in H_retval_7, H_retval_6.
    rewrite H_retval_7, H_retval_6.
    sep_apply CharArray.full_to_seg.
    cancel.
  - msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_entail_wit_12_5_learnt : solver_analyze_entail_wit_12_5_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  intros.
  bind_fact ( Znth (retval_9 - 0) (mt_levels (ms_core Mscan)) 0 <> retval_10 ) as H_Znth.
  bind_fact ( retval_10 = Zlength (mt_lim (ms_core Mact)) ) as H_retval_11.
  bind_fact ( retval_9 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_10.
  bind_fact ( order_heap_wf anz_n heap1 orderpos1 ) as H_order_heap_wf.
  bind_fact ( forall u_2 : Z, 0 <= u_2 < anz_n -> Znth u_2 orderpos1 (-1) = -1 -> Znth u_2 (ms_orderpos Mscan) (-1)
      = -1 ) as H_u_2.
  bind_fact ( retval_7 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_7.
  bind_fact ( retval_6 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_6.
  bind_fact ( analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mscan anz_focus phase Ccur j ind S0 R2
      learnt0 x Sscan Rscan learnt_scan words_scan cnt ) as H_analyze_clause_scan_inv.
  bind_fact ( Znth (retval_5 - 0) (mt_levels (ms_core Mscan)) 0 > 0 ) as H_Znth_2.
  bind_fact ( retval_5 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_5.
  bind_fact ( 0 <= j ) as H_j.
  bind_fact ( j < Zlength clause_words2 ) as H_j_2.
  bind_fact ( analysis_core_equiv Mact Mscan ) as H_analysis_core_equiv.
  bind_fact ( analysis_core_equiv M0 Mscan ) as H_analysis_core_equiv_2.
  bind_fact ( msolver_seed_shadow Mscan ) as H_msolver_seed_shadow.
  bind_fact ( phase = AnalyzeInitial ) as H_phase.
  bind_fact ( Mscan = Mact ) as H_Mscan_2.
  bind_fact ( Ccur = lits_denote clause_words2 ) as H_Ccur.
  rewrite <- H_Mscan_2 in H_retval_11.
  Left.
  destruct (ms_analyze_scan_inv_pack H_analyze_clause_scan_inv)
    as (Hreadyold & Htagsold & Hpermold & Hcntold & Hwordsold & Hwordlower).
  destruct (ms_analyze_scan_initial_pack H_phase H_analyze_clause_scan_inv)
    as (Hcert & HSold & HLold).
  msat_analyze_tag_step_open v Mnext j clause_words2 activity1
    orderpos1 heap1 var_inc1 Hreadyold H_order_heap_wf H_u_2 Htagsold.
  assert (Eview : msolver_view anz_n Mact = msolver_view anz_n Mscan).
  { apply ms_analysis_core_equiv_view.
    exact H_analysis_core_equiv. }
  assert (Htrailwf : mtrail_wf anz_n (ms_core Mscan)).
  { eapply analysis_cancel_ready_trail_wf__analyze.
    all: eassumption. }
  set (q := Znth j clause_words2 0).
  assert (HqC : In (lit_denote q) Ccur).
  { rewrite H_Ccur.
    apply lits_denote_in.
    unfold q.
    apply Znth_In.
    split.
    - exact H_j.
    - exact H_j_2. }
  destruct Hcert as [_ [Hfalse [HwfC [HndC [lcur [Hlcur Hlevcur]]]]]].
  destruct (eval_partial_false_shape _ _
    (Hfalse (lit_denote q) HqC)) as [b [Hass _]].
  assert (Eqv : literal_var (lit_denote q) = v).
  { rewrite lit_var_c_denote.
    unfold q, v.
    replace (j - 0) with j by lia.
    reflexivity. }
  assert (Hpermnew : Permutation (ms_tagged Mscan ++ (v :: nil))
      (analyze_tags Sscan Rscan
        (learnt_scan ++ (lit_denote q :: nil)))).
  { rewrite <- Eqv.
    apply ms_analyze_tags_perm_snoc_l.
    exact Hpermold. }
  assert (Hmt : mt_pv (ms_core Mscan) v = Some b).
  { rewrite mt_pv_nonneg by (unfold v; lia).
    rewrite H_Mscan_2.
    rewrite Eqv in Hass.
    exact Hass. }
  destruct (trail_pos (ms_core Mscan) v) as [rq|] eqn:Hrank.
  2: { pose proof (proj2 (view_unassigned_iff anz_n (ms_core Mscan) v Htrailwf)
         Hrank) as Hnone.
       rewrite Hmt in Hnone.
       discriminate. }
  msat_analyze_initial_level_readback v anz_n Mact Mscan rq
    Hrank Htrailwf Eview H_retval_5 H_Znth_2 H_retval_10 H_retval_11 H_Znth.
  msat_analyze_offlevel_flags anz_n Mact q dq Hlevq Hdqne Eqv Eview.
  assert (Hneqcur : literal_var lcur <> v).
  { intro Heq.
    rewrite Heq, Hlevq in Hlevcur.
    injection Hlevcur as Ecur.
    rewrite <- H_Mscan_2 in Ecur.
    lia. }
  assert (Hn2 : 2 <= anz_n).
  { rewrite Forall_forall in HwfC.
    pose proof (HwfC (lit_denote q) HqC) as Hqwf.
    pose proof (HwfC lcur Hlcur) as Hcurwf.
    unfold literal_wf, var_in_range in Hqwf, Hcurwf.
    rewrite Eqv in Hqwf.
    lia. }
  assert (HLempty : learnt_scan = nil).
  { rewrite HLold.
    subst j.
    unfold sublist, analyze_start_learnt.
    cbn.
    reflexivity. }
  assert (Htailnil : tl words_scan = nil).
  { unfold lits_denote in Hwordsold.
    rewrite HLempty in Hwordsold.
    apply map_eq_nil in Hwordsold.
    exact Hwordsold. }
  assert (Hwordlenold : Zlength words_scan = 1).
  { destruct words_scan as [|w ws].
    - rewrite Zlength_nil in Hwordlower.
      lia.
    - cbn in Htailnil.
      subst ws.
      reflexivity. }
  assert (Hwordlennew : 1 <= Zlength (words_scan ++ (q :: nil)) <= anz_n).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia. }
  assert (Hwordsnext : lits_denote (tl (words_scan ++ (q :: nil))) =
      learnt_scan ++ (lit_denote q :: nil)).
  { destruct words_scan as [|w ws].
    - rewrite Zlength_nil in Hwordlower.
      lia.
    - cbn in Htailnil.
      subst ws.
      cbn [lits_denote].
      rewrite HLempty.
      reflexivity. }
  msat_analyze_start_step_word q anz_n Mact Ccur j clause_words2 Sscan
    learnt_scan H_Ccur H_j_2 HSold HLold Hat Hbelow.
  assert (Hinv : analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mnext
      anz_focus phase Ccur (j + 1) ind S0 R2 learnt0 x
      Sscan Rscan (learnt_scan ++ (lit_denote q :: nil))
      (words_scan ++ (q :: nil)) cnt).
  { msat_analyze_scan_inv_word Mnext phase H_Ccur Hwordlennew
      Hwordsnext HSnext HLnext. }
  msat_analyze_tag_step_carry Mnext Mact M0 H_analysis_core_equiv
    H_analysis_core_equiv_2 H_msolver_seed_shadow.
  Exists Mnext S0 R2 learnt0 x Sscan Rscan
    (learnt_scan ++ (lit_denote q :: nil)) (words_scan ++ (q :: nil))
    activity_ptr_scan orderpos_ptr_scan.
  split_pure_spatial.
  - msat_analyze_tag_step_frame Mnext Mscan v activity1 orderpos1
      heap1 var_inc1 c is_learnt2 clause_words2.
    msat_cancel_sound.
    rewrite <- H_Mscan_2.
    fold v in H_retval_7, H_retval_6.
    rewrite H_retval_7, H_retval_6.
    replace (j - 0) with j by lia.
    fold q.
    sep_apply CharArray.full_to_seg.
    cancel.
  - msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_26_pure : solver_analyze_partial_solve_wit_26_pure.
Proof.
  LLM_pre_process ltac:(lia). split_pures; msat_analyze_cancel_heap_tail.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_55_learnt_pure : solver_analyze_partial_solve_wit_55_learnt_pure.
Proof.
  (LLM_pre_process ltac:(lia || int_auto)); msat_analyze_clause_word_range anz_n j clause_words2 0.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_57_learnt_pure : solver_analyze_partial_solve_wit_57_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_analyze_open_at in *.
  msat_analyze_word_range_context anz_n j clause_words2.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_63_learnt_pure : solver_analyze_partial_solve_wit_63_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia). bind_fact ( Forall (lit_wf_c anz_n) clause_words2 ) as H_Forall.
  split_pures; msat_analyze_learnt_lit_range_tail H_Forall anz_n clause_words2 j.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_64_learnt_pure : solver_analyze_partial_solve_wit_64_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia). bind_fact ( Forall (lit_wf_c anz_n) clause_words2 ) as H_Forall.
  split_pures; msat_analyze_learnt_lit_range_tail H_Forall anz_n clause_words2 j.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_92_learnt_pure : solver_analyze_partial_solve_wit_92_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_analyze_clause_word_int_range_via_wf j clause_words2 Hlit.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_109_learnt_pure : solver_analyze_partial_solve_wit_109_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia).
  msat_analyze_close_clause_word_range_any_index anz_n clause_words2 j.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_113_learnt_pure_split_goal_1 :
  solver_analyze_partial_solve_wit_113_learnt_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mscan
    anz_focus phase Ccur j ind S0 R2 learnt0 x Sscan Rscan learnt_scan
    words_scan cnt) as Hscan.
  destruct Hscan as [Hready _].
  unfold analysis_cancel_ready in Hready.
  destruct Hready as [Mbase [Hcancel [Hequiv [Hheap _]]]].
  unfold order_heap_wf, msolver_heap in Hheap.
  dump_pre_spatial.
  exact Hheap.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_113_learnt_pure_split_goal_2 :
  solver_analyze_partial_solve_wit_113_learnt_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (DoubleArray.seg_Zlength
    activity_ptr_scan 0 anz_n (ms_activity Mscan)).
  Intros_p Hactivity.
  replace (anz_n - 0) with anz_n in Hactivity by lia.
  dump_pre_spatial.
  exact Hactivity.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_113_learnt_pure :
  solver_analyze_partial_solve_wit_113_learnt_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_analyze_partial_solve_wit_113_learnt_pure_split_goal_1.
  - Goal_apply proof_of_solver_analyze_partial_solve_wit_113_learnt_pure_split_goal_2.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_144_pure : solver_analyze_partial_solve_wit_144_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( analyze_resolution_exit anz_n anz_F anz_A_arr K Mresolution anz_focus p words_before ) as
      H_analyze_resolution_exit.
  bind_fact ( 2 * anz_n <= INT_MAX ) as Htwo.
  destruct H_analyze_resolution_exit as
    [Hready [_ [_ [x [R [learnt_exit [r Hexist]]]]]]].
  destruct Hexist as [Hx [Hr [Htrail _]]].
  unfold msolver_view, view_of in Hr.
  pose proof (trail_pos_bound _ _ _ Hr) as Hrng.
  assert (Hi : 0 <= Z.of_nat r < Zlength (mt_trail (ms_core Mresolution))) by lia.
  msat_analyze_trail_lit Hready (Z.of_nat r) Hi as Hlit.
  rewrite Htrail in Hlit.
  unfold lit_wf_c in Hlit.
  split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_1 :
  solver_analyze_partial_solve_wit_161_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact (analyze_clause_cert anz_n anz_F Mmin words_uip) as H_cert.
  bind_fact (analyze_minimize_loop_inv anz_n Mmin words_uip kept removed
    words_min T i j) as H_inv.
  bind_fact (incl (map lit_var_c words_min)
    (map lit_var_c (mt_trail (ms_core Mmin)))) as H_incl.
  bind_fact (0 <= i) as H_i_low.
  bind_fact (i < Zlength words_min) as H_i_high.
  pose proof (msat_analyze_minimize_scan_assigned anz_n anz_F Mmin words_uip
    kept removed words_min T i j H_cert H_inv H_incl H_i_low H_i_high)
    as Hbelow.
  bind_fact (retval_2 = lit_var_c (Znth (i - 0) words_min 0)) as H_retval.
  assert (Htrail : In (lit_var_c (Znth (i - 0) words_min 0))
    (map lit_var_c (mt_trail (ms_core Mmin)))).
  { apply H_incl.
    apply in_map.
    apply Znth_In.
    lia. }
  subst retval_2.
  dump_pre_spatial.
  exact Htrail.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_2 :
  solver_analyze_partial_solve_wit_161_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact (incl (map lit_var_c words_min) (ms_tagged Mmin)) as H_incl.
  bind_fact (0 <= i) as H_i_low.
  bind_fact (i < Zlength words_min) as H_i_high.
  bind_fact (retval_2 = lit_var_c (Znth (i - 0) words_min 0)) as H_retval.
  assert (Htagged : In (lit_var_c (Znth (i - 0) words_min 0))
    (ms_tagged Mmin)).
  { apply H_incl.
    apply in_map.
    apply Znth_In.
    lia. }
  subst retval_2.
  dump_pre_spatial.
  exact Htagged.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_3 :
  solver_analyze_partial_solve_wit_161_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact (analyze_clause_cert anz_n anz_F Mmin words_uip) as H_cert.
  bind_fact (analyze_minimize_loop_inv anz_n Mmin words_uip kept removed
    words_min T i j) as H_inv.
  bind_fact (incl (map lit_var_c words_min)
    (map lit_var_c (mt_trail (ms_core Mmin)))) as H_incl.
  bind_fact (0 <= i) as H_i_low.
  bind_fact (i < Zlength words_min) as H_i_high.
  pose proof (msat_analyze_minimize_scan_assigned anz_n anz_F Mmin words_uip
    kept removed words_min T i j H_cert H_inv H_incl H_i_low H_i_high)
    as Hbelow.
  bind_fact (retval_2 = lit_var_c (Znth (i - 0) words_min 0)) as H_retval.
  subst retval_2.
  dump_pre_spatial.
  exact Hbelow.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_4 :
  solver_analyze_partial_solve_wit_161_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact (Znth (retval_2 - 0) (ms_reason_words Mmin) 0 <> 0) as Hreason.
  bind_fact (retval_2 = lit_var_c (Znth (i - 0) words_min 0)) as H_retval.
  subst retval_2.
  dump_pre_spatial.
  replace (lit_var_c (Znth (i - 0) words_min 0) - 0)
    with (lit_var_c (Znth (i - 0) words_min 0)) in Hreason by lia.
  exact Hreason.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_161_pure :
  solver_analyze_partial_solve_wit_161_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_1.
  - Goal_apply proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_2.
  - Goal_apply proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_3.
  - Goal_apply proof_of_solver_analyze_partial_solve_wit_161_pure_split_goal_4.
Qed.


(* Already provided by the generated auto proof.
Lemma proof_of_solver_analyze_safety_wit_48_learnt : solver_analyze_safety_wit_48_learnt.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 split_pures.
 - dump_pre_spatial. msat_analyze_bound_scan_index_by_nodup anz_n Ccur j Hinv clause_words2.
 - dump_pre_spatial. lia.
Qed.
*)


Lemma proof_of_solver_analyze_which_implies_wit_4 : solver_analyze_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
    bind_fact ( analyze_resolution_loop_inv anz_n anz_F anz_A_arr K Mcur anz_focus phase c Ccur words cnt ind p ) as
      H_analyze_resolution_loop_inv.
  bind_fact ( is_tag c = msat_true ) as H_is_tag.
  pose proof H_analyze_resolution_loop_inv as H_analyze_resolution_loop_inv_folded.
  unfold msat_true in H_is_tag.
  destruct H_analyze_resolution_loop_inv as
    [Hready [Hind [Hwords [Hroot [Htags Hphase]]]]].
  destruct phase.
  - cbn in Hphase.
    destruct Hphase as
      [Hp [Hcnt [Hqtail [Hcert [Hconflict [Htagged Hlearnt]]]]]].
    pose proof Hready as Hreadycopy.
    destruct Hreadycopy as [Mready [Hcancel [Hequiv Hrest]]].
    destruct Hcancel as [[Hpending Hweak] Hcancelrest].
    assert (Hshape_db :
      solver_shape Mready /\ db_wf anz_n (msolver_db Mready)).
    { destruct K as [A_inst | A_proc]; cbn in Hweak.
      - split; [exact (msw_shape Hweak) | exact (msw_db_wf Hweak)].
      - split; [exact (msa_shape Hweak) | exact (msa_db_wf Hweak)]. }
    destruct Hshape_db as [Hshape0 Hdb0].
    destruct Hequiv as
      [Esize [_ [_ [Ecore [_ [Ewords [Ereason
        [Eprob [Elearnt [Ebinary Erest]]]]]]]]]].
    assert (Hbinary_not_tag : is_tag (ms_binary Mcur) = false).
    { rewrite Ebinary. apply solver_shape_binary_not_tag. exact Hshape0. }
    assert (Hdb : db_wf anz_n (msolver_db Mcur)).
    { unfold msolver_db in *. rewrite Eprob, Elearnt. exact Hdb0. }
    destruct Hconflict as
      [[Hc [HC Hout]] | [co [Hnotbin [Hin HC]]]].
    + subst c. rewrite Hbinary_not_tag in H_is_tag. discriminate.
    + pose proof (db_wf_even anz_n (msolver_db Mcur) c co Hdb Hin) as Heven.
      pose proof (even_not_tag c Heven) as Hnottag.
      rewrite H_is_tag in Hnottag. discriminate.
  - cbn in Hphase.
    destruct Hphase as [S [R [learnt [x Hphase]]]].
    destruct Hphase as (Hpnot & Hx & HxS & Htrail & Hrank & Hmax & Hlit & Hcnt &
        Hcntpos & Hc & Hreason & Htarget & Hfocus & Hvalid & Hent & HCwf & HCnodup &
        Hainv & Hlearnt & Hperm).
    pose proof Hainv as Hainv'.
    destruct Hainv' as [_ [_ [HS Hainvrest]]].
    rewrite Forall_forall in HS.
    pose proof (HS x HxS) as Hxlevel.
    Exists S R learnt x.
    msat_manual_entailer_with ltac:(lia).
Qed.


