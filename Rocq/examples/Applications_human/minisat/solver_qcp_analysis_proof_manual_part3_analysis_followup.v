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
Lemma proof_of_solver_analyze_entail_wit_10_1_learnt : solver_analyze_entail_wit_10_1_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_analyze_open_at in *.
  msat_analyze_scan_entry Mact phase Ccur clause_words2 is_learnt2 orderpos_ptr_clause activity_ptr_clause.
Qed.


Lemma proof_of_solver_analyze_entail_wit_12_1_learnt : solver_analyze_entail_wit_12_1_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  intros.
  bind_fact ( Znth (retval_9 - 0) (mt_levels (ms_core Mscan)) 0 = retval_10 ) as H_Znth.
  bind_fact ( retval_10 = Zlength (mt_lim (ms_core Mact)) ) as H_retval_11.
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
  bind_fact ( Mscan = Mact ) as H_Mscan_2.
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
  {
    msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase.
  }
  assert (HLold : learnt_scan = analyze_start_learnt (msolver_view anz_n Mact)
      (sublist 0 j Ccur)).
  {
    msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase.
  }
  assert (Hreadynew : analysis_cancel_ready anz_n anz_F anz_A_arr K Mnext anz_focus).
  {
    unfold Mnext.
    apply ms_analyze_tag_step_cancel_ready.
    - exact Hreadyold.
    - exact H_order_heap_wf.
    - exact H_u_2.
  }
  assert (Htagsnew : analysis_tags_exact anz_n (replace_Znth v 1 (ms_tags Mscan))
      (ms_tagged Mscan ++ (v :: nil))).
  {
    apply ms_analysis_tags_exact_snoc.
    - exact Htagsold.
    - unfold v; lia.
    - unfold v in *; lia.
  }
  assert (Hpermnew : Permutation (ms_tagged Mscan ++ (v :: nil))
      (analyze_tags (Sscan ++ (v :: nil)) Rscan learnt_scan)).
  {
    apply ms_analyze_tags_perm_snoc_s.
    exact Hpermold.
  }
  assert (Hcert : propagation_conflict_cert anz_n anz_F Mact Ccur).
  {
    msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase.
  }
  assert (Htrailwf : mtrail_wf anz_n (ms_core Mscan)).
  {
    eapply analysis_cancel_ready_trail_wf__analyze; eassumption.
  }
  set (q := Znth j clause_words2 0).
  assert (HqC : In (lit_denote q) Ccur).
  {
    rewrite H_Ccur.
    apply lits_denote_in.
    unfold q.
    apply Znth_In.
    split.
    - exact H_j.
    - exact H_j_2.
  }
  destruct Hcert as [_ [Hfalse [_ [_ _]]]].
  destruct (eval_partial_false_shape _ _
    (Hfalse (lit_denote q) HqC)) as [b [Hass _]].
  assert (Eqv : literal_var (lit_denote q) = v).
  {
    rewrite lit_var_c_denote.
    unfold q, v.
    replace (j - 0) with j by lia.
    reflexivity.
  }
  assert (Hmt : mt_pv (ms_core Mscan) v = Some b).
  { rewrite mt_pv_nonneg by (unfold v; lia).
    rewrite H_Mscan_2. rewrite Eqv in Hass. exact Hass. }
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
    replace (v - 0) with v in H_Znth by lia.
    rewrite <- H_Mscan_2 in H_Znth. lia. }
  assert (Hat : at_current_level_b (msolver_view anz_n Mact) (lit_denote q) = true).
  { apply (proj2 (at_current_level_b_true_iff _ _)).
    rewrite Eqv, <- H_Mscan_2.
    unfold msolver_view, view_of. cbn [level_of current_level].
    rewrite Hrank. cbn. f_equal. exact Hdqcur. }
  assert (Hbelow : below_current_b (msolver_view anz_n Mact) (lit_denote q) = false).
  { unfold below_current_b.
    rewrite Eqv, <- H_Mscan_2.
    unfold msolver_view, view_of. cbn [level_of current_level].
    rewrite Hrank. cbn. rewrite Hdqcur, Z.ltb_irrefl, Bool.andb_false_r.
    reflexivity. }
  msat_analyze_start_step_tag q v anz_n Mact Ccur j clause_words2
    Sscan learnt_scan H_Ccur H_j_2 HSold HLold Hat Hbelow Eqv.
  assert (Hinv : analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mnext anz_focus phase Ccur
      (j + 1) ind S0 R2 learnt0 x
      (Sscan ++ (v :: nil)) Rscan learnt_scan words_scan (cnt + 1)).
  {
    msat_analyze_scan_inv_tag Mnext phase H_Ccur HSnext HLnext.
  }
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
    rewrite H_Mscan_2.
    cancel.
  - msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_entail_wit_12_16_learnt : solver_analyze_entail_wit_12_16_learnt.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_analyze_open_at.
  intros.
  bind_fact ( Znth (retval_5 - 0) (mt_levels (ms_core Mscan)) 0 <= 0 ) as H_Znth.
  bind_fact ( retval_5 = lit_var_c (Znth (j - 0) clause_words2 0) ) as H_retval_5.
  bind_fact ( 0 <= j ) as H_j.
  bind_fact ( j < Zlength clause_words2 ) as H_j_2.
  bind_fact ( analysis_core_equiv Mact Mscan ) as H_analysis_core_equiv.
  bind_fact ( analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mscan anz_focus phase Ccur j ind S0 R2
      learnt0 x Sscan Rscan learnt_scan words_scan cnt ) as H_analyze_clause_scan_inv.
  bind_fact ( phase = AnalyzeSelected ) as H_phase.
  bind_fact ( Ccur = lits_denote clause_words2 ) as H_Ccur.
  Right.
  set (q := Znth j clause_words2 0).
  set (v := lit_var_c q).
  assert (Eqv : literal_var (lit_denote q) = v).
  { rewrite lit_var_c_denote. reflexivity. }
  assert (Eview : msolver_view anz_n Mact = msolver_view anz_n Mscan)
    by (apply ms_analysis_core_equiv_view; exact H_analysis_core_equiv).
  assert (Hready : analysis_cancel_ready anz_n anz_F anz_A_arr K Mscan anz_focus)
    by (msat_analyze_scan_inv_part H_analyze_clause_scan_inv).
  assert (Hrootlt :
      ms_root_level Mscan < Zlength (mt_lim (ms_core Mscan)))
    by (msat_analyze_scan_inv_part H_analyze_clause_scan_inv).
  pose proof (analysis_cancel_ready_trail_wf__analyze
    anz_n anz_F anz_A_arr K Mscan anz_focus Hready) as Htrailwf.
  assert (Hrootnonneg : 0 <= ms_root_level Mscan).
  { destruct Hready as [Mentry [[[_ Hbase] _] [Hequiv _]]].
    assert (Eroot : ms_root_level Mscan = ms_root_level Mentry).
    { unfold analysis_core_equiv in Hequiv. tauto. }
    rewrite Eroot.
    destruct K; [pose proof (msw_shape Hbase) as Hshape |
                 pose proof (msa_shape Hbase) as Hshape];
      unfold solver_shape in Hshape; tauto. }
  assert (Hcurpos : 0 < Zlength (mt_lim (ms_core Mscan))) by lia.
  assert (Hphys : Znth v (mt_levels (ms_core Mscan)) 0 <= 0).
  { replace (j - 0) with j in H_retval_5 by lia.
    fold q in H_retval_5. fold v in H_retval_5.
    rewrite H_retval_5 in H_Znth.
    replace (v - 0) with v in H_Znth by lia. exact H_Znth. }
  assert (Hclass :
      at_current_level_b (msolver_view anz_n Mact) (lit_denote q) = false /\
      below_current_b (msolver_view anz_n Mact) (lit_denote q) = false).
  { destruct (trail_pos (ms_core Mscan) v) as [rq|] eqn:Hrank.
    - pose proof (trail_pos_bound (ms_core Mscan) v rq Hrank) as Hrqb.
      pose proof (mtw_levels_agree Htrailwf (Z.of_nat rq) ltac:(lia))
        as Hagree.
      rewrite (trail_pos_var (ms_core Mscan) v rq Hrank) in Hagree.
      set (dq := level_of_index (ms_core Mscan) (Z.of_nat rq)).
      assert (Hlev : level_of (msolver_view anz_n Mact) v = Some dq).
      { rewrite Eview. unfold msolver_view, view_of.
        cbn [level_of]. rewrite Hrank. reflexivity. }
      assert (Hdqle : dq <= 0).
      { unfold dq. rewrite <- Hagree. exact Hphys. }
      split.
      + unfold at_current_level_b. rewrite Eqv, Hlev.
        rewrite Eview, msolver_view_current_level.
        apply Z.eqb_neq. lia.
      + unfold below_current_b. rewrite Eqv, Hlev.
        destruct (0 <? dq)%Z eqn:Hdq.
        * apply Z.ltb_lt in Hdq. lia.
        * reflexivity.
    - assert (Hlev : level_of (msolver_view anz_n Mact) v = None).
      { rewrite Eview. unfold msolver_view, view_of.
        cbn [level_of]. rewrite Hrank. reflexivity. }
      split; [unfold at_current_level_b|unfold below_current_b];
        rewrite Eqv, Hlev; reflexivity. }
  destruct Hclass as [Hat Hbelow].
  assert (HSold : Sscan = resolve_S (msolver_view anz_n Mact) x
      (sublist 1 j Ccur) S0 R2 learnt0) by (msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase).
  assert (HLold : learnt_scan = resolve_learnt (msolver_view anz_n Mact)
      (sublist 1 j Ccur) S0 R2 learnt0) by (msat_analyze_scan_inv_part H_analyze_clause_scan_inv H_phase).
  assert (Hprefix : sublist 1 (j + 1) Ccur =
      sublist 1 j Ccur ++ (lit_denote q :: nil))
    by (unfold q; exact (ms_analyze_sublist_snoc clause_words2 Ccur 1 j
          H_Ccur ltac:(lia) ltac:(lia) H_j_2)).
  assert (HSnext : Sscan = resolve_S (msolver_view anz_n Mact) x
      (sublist 1 (j + 1) Ccur) S0 R2 learnt0).
  { unfold resolve_S, resolve_new_S in *.
    rewrite Hprefix, filter_app, map_app, filter_app.
    cbn [filter map]. rewrite Hat. cbn [filter map].
    rewrite HSold. rewrite !app_nil_r. reflexivity. }
  assert (HLnext : learnt_scan = resolve_learnt (msolver_view anz_n Mact)
      (sublist 1 (j + 1) Ccur) S0 R2 learnt0).
  { unfold resolve_learnt, resolve_new_lits in *.
    rewrite Hprefix, filter_app. cbn [filter].
    rewrite Hbelow. cbn [andb filter].
    rewrite HLold. rewrite !app_nil_r. reflexivity. }
  assert (Hinv : analyze_clause_scan_inv anz_n anz_F anz_A_arr K Mact Mscan anz_focus phase
      Ccur (j + 1) ind S0 R2 learnt0 x Sscan Rscan
      learnt_scan words_scan cnt).
  { msat_analyze_scan_unchanged_close phase H_Ccur HSnext HLnext. }
  Exists Mscan S0 R2 learnt0 x Sscan Rscan learnt_scan words_scan activity_ptr_scan orderpos_ptr_scan.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_entail_wit_30 : solver_analyze_entail_wit_30.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analysis_tags_exact anz_n (ms_tags Mstats) (ms_tagged Mstats) ) as H_analysis_tags_exact.
  pose proof (analyze_clear_start__analyze anz_n (ms_tags Mstats) (ms_tagged Mstats)
    H_analysis_tags_exact) as Hstart.
  sep_apply_l_atomic (store_int_undef_store_int (&( "j")) j).
  sep_apply_l_atomic (store_uint_undef_store_uint (&( "minl")) minl_v).
  destruct (Z.eq_dec (Zlength (ms_tagged Mstats)) 0) as [Hzero | Hnonzero].
  - Left. Exists (ms_tags Mstats).
    split_pure_spatial.
    + cancel (&( "minl") # UInt |->_).
      cancel.
    + split_pures; dump_pre_spatial; solve [auto | lia].
  - assert (Hpositive : 0 < Zlength (ms_tagged Mstats)) by lia.
    pose proof (analysis_tags_exact_index_range__analyze
      anz_n (ms_tags Mstats) (ms_tagged Mstats) 0 H_analysis_tags_exact ltac:(lia)) as Hhead.
    Right. Exists (ms_tags Mstats).
    split_pure_spatial.
    + cancel (&( "minl") # UInt |->_).
      cancel.
    + split_pures; dump_pre_spatial; solve [auto | lia].
Qed.



Lemma proof_of_solver_analyze_entail_wit_32 : solver_analyze_entail_wit_32.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( analyze_clear_loop_inv anz_n i (ms_tagged Mstats) (ms_tags Mstats) tags_now ) as
      H_analyze_clear_loop_inv.
  pose proof (analyze_clear_done__analyze anz_n i (ms_tagged Mstats) (ms_tags Mstats) tags_now
    H_analyze_clear_loop_inv ltac:(lia)) as Hdone.
  sep_apply (Veci.rep_ptr_rep (&( s # struct "solver_t" ->ₛ "tagged")) tagged
    (sublist 0 0 (ms_tagged Mstats))).
  Exists tags_now (sublist 0 0 (ms_tagged Mstats)).
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
Qed.



Lemma proof_of_solver_analyze_partial_solve_wit_35_pure : solver_analyze_partial_solve_wit_35_pure.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact ( retval_2 = clause_hdr_word is_learnt_now (Zlength clause_words) % 2 ) as H_retval_2.
  bind_fact ( analyze_resolution_loop_inv anz_n anz_F anz_A_arr K Mcur anz_focus phase c Ccur words cnt ind p
      ) as H_analyze_resolution_loop_inv.
  bind_fact ( 0 < c ) as H_c.
  bind_fact ( is_tag c = msat_false ) as H_is_tag.
  assert (Hlearnt_now : is_learnt_now = msat_true).
  { destruct is_learnt_now.
    - reflexivity.
    - unfold clause_hdr_word in H_retval_2.
      remember (Zlength clause_words) as z.
      assert (Hz : 0 <= z).
      { subst z. apply Zlength_nonneg. }
      destruct z as [|zpos|zneg].
      + change (retval_2 = 0) in H_retval_2. lia.
      + simpl in H_retval_2.
        assert (Hrem : Z.rem (Z.pos (xO zpos)) 2 = 0).
        { rewrite Pos2Z.inj_xO, Z.mul_comm. apply Z.rem_mul. lia. }
        rewrite Hrem in H_retval_2.
        lia.
      + lia. }
  unfold msat_true in Hlearnt_now.
  pose proof H_analyze_resolution_loop_inv as Hloop.
  unfold analyze_resolution_loop_inv in Hloop.
  destruct Hloop as [Hready _].
  destruct (analysis_cancel_ready_db_tags__analyze
    anz_n anz_F anz_A_arr K Mcur anz_focus Hready) as [Hprob [Hlearnt Hcla]].
  split_pures.
  - dump_pre_spatial.
    exact Hcla.
  - unfold analysis_clause_remainder.
    Split.
    + Intros_p Hbinary.
      dump_pre_spatial.
      destruct Hbinary as [_ [Hnotlearnt _]].
      congruence.
    + Intros_p Hreal.
      unfold clause_db_pair_remainder.
      Split.
      * Intros co pre post.
        dump_pre_spatial.
        match goal with
        | Hfocus : ms_prob Mcur = _ /\ _ |- _ =>
            destruct Hfocus as [Hdecomp [_ Htag]]
        end.
        assert (Hin : In (c, co) (ms_prob Mcur)).
        { rewrite Hdecomp. apply in_or_app. right. left. reflexivity. }
        unfold prob_db in Hprob.
        rewrite Forall_forall in Hprob.
        specialize (Hprob _ Hin).
        simpl in Hprob.
        congruence.
      * Intros co pre post.
        dump_pre_spatial.
        match goal with
        | Hfocus : ms_learnt Mcur = _ /\ _ |- _ =>
            destruct Hfocus as [Hdecomp _]
        end.
        unfold db_words.
        rewrite Hdecomp, map_app.
        simpl.
        apply in_or_app. right. left. reflexivity.
  - dump_pre_spatial.
    exact Hlearnt_now.
Qed.

Lemma proof_of_solver_analyze_partial_solve_wit_71_learnt_pure : solver_analyze_partial_solve_wit_71_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_analyze_word_range_context anz_n j clause_words2.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_98_learnt_pure : solver_analyze_partial_solve_wit_98_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia).
  msat_analyze_close_clause_word_range_any_index anz_n clause_words2 j.
Qed.


Lemma proof_of_solver_analyze_partial_solve_wit_117_learnt_pure : solver_analyze_partial_solve_wit_117_learnt_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Forall_Znth_elim _ _ _ 0 j PreH24 (conj PreH25 PreH26)) as Hlit.
  unfold lit_wf_c in Hlit.
  replace (j - 0) with j by lia.
  split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_solver_analyze_safety_wit_2 : solver_analyze_safety_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( analysis_cancel_ready anz_n anz_F anz_A_arr K M0 anz_focus ) as H_analysis_cancel_ready.
  destruct H_analysis_cancel_ready as [Mentry [Hcancel [Hequiv Hrest]]].
  destruct Hcancel as [[Hpending Hweak] Hcancel_rest].
  destruct K; cbn in Hweak.
  - pose proof (msw_shape Hweak) as Hshape.
    unfold solver_shape in Hshape.
    unfold analysis_core_equiv in Hequiv.
    assert (Hbounds :
      ms_qtail M0 - 1 <= INT_MAX /\ INT_MIN <= ms_qtail M0 - 1) by lia.
    (Intros; split_pures; dump_pre_spatial; solve [auto | (lia)]).
  - pose proof (msa_shape Hweak) as Hshape.
    unfold solver_shape in Hshape.
    unfold analysis_core_equiv in Hequiv.
    assert (Hbounds :
      ms_qtail M0 - 1 <= INT_MAX /\ INT_MIN <= ms_qtail M0 - 1) by lia.
    msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_safety_wit_37_learnt : solver_analyze_safety_wit_37_learnt.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_analyze_scan_count_bound.
Qed.


(* Already provided by the generated auto proof.
Lemma proof_of_solver_analyze_safety_wit_51_learnt : solver_analyze_safety_wit_51_learnt.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 split_pures.
 - dump_pre_spatial. msat_analyze_bound_scan_index_by_nodup anz_n Ccur j Hinv clause_words2.
 - dump_pre_spatial. lia.
Qed.
*)


Lemma proof_of_solver_analyze_safety_wit_53_learnt : solver_analyze_safety_wit_53_learnt.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 split_pures; dump_pre_spatial.
 - msat_analyze_bound_scan_index_by_nodup anz_n Ccur j Hinv clause_words2.
 - lia.
Qed.


Lemma proof_of_solver_analyze_which_implies_wit_2 : solver_analyze_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | Hready : analysis_cancel_ready ?n ?F ?A ?K ?Msol ?focus |-
      solver_rep_analyze_at ?s ?Msol ?reasons ?levels ?trail ?tags ?wl |-- _ =>
      let Hsize := fresh "Hsize" in
      pose proof (analysis_cancel_ready_reason_core n F A K Msol focus Hready)
        as [Hsize _];
      sep_apply (solver_rep_analyze_at_open
        s Msol n reasons levels trail tags wl (eq_sym Hsize))
  end.
  Intros activity orderpos.
  Exists activity orderpos.
  unfold msat_false.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_which_implies_wit_8 : solver_analyze_which_implies_wit_8.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (CharArray.full_Zlength tags anz_n
    (replace_Znth (lit_var_c q) 1 (ms_tags Mcur))).
  Exists (replace_Znth (lit_var_c q) 1 (ms_tags Mcur)).
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_analyze_which_implies_wit_33 : solver_analyze_which_implies_wit_33.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Forall_Znth_elim
    _ _ words_compact 0 i PreH1 ltac:(lia)) as Hwf.
  replace (i - 0) with i by lia.
  pose proof (lit_var_c_in_range anz_n _ Hwf) as Hrange.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_lit_removable_entail_wit_6_2 : solver_lit_removable_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( retval_6 = lit_var_c retval_5 ) as H_retval_8.
  bind_fact ( retval_5 = tag_lit (Znth (Znth (Zlength stack_now - 1) stack_now 0) (ms_reason_words M0) 0) ) as
      H_retval_5.
  bind_fact ( 0 <= lit_var_c (tag_lit (Znth (Znth (Zlength stack_now - 1) stack_now 0) (ms_reason_words M0) 0)) ) as
      H_lit_var_c.
  bind_fact ( lit_var_c (tag_lit (Znth (Znth (Zlength stack_now - 1) stack_now 0) (ms_reason_words M0) 0)) < lrm_n )
      as H_lit_var_c_2.
  bind_fact ( top = Zlength (ms_tagged M0) ) as H_top.
  bind_fact ( analysis_tags_exact lrm_n tags_now tagged_now ) as H_analysis_tags_exact.
  replace (retval_3 - 1) with (Zlength stack_now - 1) in * by lia.
  subst stack_after.
  assert (Hrollback : removable_rollback_inv lrm_n top top (ms_tagged M0)
    (ms_tags M0) tags_now tagged_now tags_now).
  { eapply removable_rollback_start__lit_removable; eauto. }
  assert (Htop0 : 0 <= top).
  { rewrite H_top. apply Zlength_nonneg. }
  assert (Hr8 : 0 <= retval_6 < lrm_n).
  { rewrite H_retval_8, H_retval_5. split; [exact H_lit_var_c | exact H_lit_var_c_2]. }
  lazymatch type of (store_int_undef_store_int (&( "v")) retval_6) with
  | ?A1 |-- ?B1 =>
  lazymatch type of (store_ptr_undef_store_ptr (&( "c"))
    (Znth (Znth (Zlength stack_now - 1) stack_now 0)
      (ms_reason_words M0) 0)) with
  | ?A2 |-- ?B2 =>
  lazymatch type of (store_int_undef_store_int (&( "v"))
    (Znth (Zlength stack_now - 1) stack_now 0)) with
  | ?A3 |-- ?B3 =>
  lazymatch type of (store_ptr_undef_store_ptr (&( "reasons")) reasons_ptr) with
  | ?A4 |-- ?B4 =>
  lazymatch type of (store_ptr_undef_store_ptr (&( "levels")) levels_ptr) with
  | ?A5 |-- ?B5 =>
      assert (Hundef : A1 ** A2 ** A3 ** A4 ** A5 |-- B1 ** B2 ** B3 ** B4 ** B5)
  end end end end end.
  { sep_apply (store_int_undef_store_int (&( "v")) retval_6).
    sep_apply (store_ptr_undef_store_ptr (&( "c"))
      (Znth (Znth (Zlength stack_now - 1) stack_now 0)
        (ms_reason_words M0) 0)).
    sep_apply (store_int_undef_store_int (&( "v"))
      (Znth (Zlength stack_now - 1) stack_now 0)).
    sep_apply
      (store_ptr_undef_store_ptr (&( "reasons")) reasons_ptr).
    sep_apply
      (store_ptr_undef_store_ptr (&( "levels")) levels_ptr).
    cancel. }
  sep_apply Hundef. clear Hundef.
  msat_restore_array_read PtrArray.missing_i_merge_to_seg
    reasons_ptr retval_6 lrm_n (ms_reason_words M0).
  msat_restore_array_read IntArray.missing_i_merge_to_seg
    levels_ptr retval_6 lrm_n (mt_levels (ms_core M0)).
  msat_restore_array_read CharArray.missing_i_merge_to_seg
    tags_ptr retval_6 lrm_n tags_now.
  sep_apply (Veci.rep_ptr_rep (&( s # struct "solver_t" ->ₛ "stack")) p
    (sublist 0 (Zlength stack_now - 1) stack_now)).
  destruct (Z_lt_ge_dec top (Zlength tagged_now)) as [Hlt | Hge].
  - assert (Htagvar : 0 <= Znth top tagged_now 0 < lrm_n).
    { unfold analysis_tags_exact in H_analysis_tags_exact.
      destruct H_analysis_tags_exact as [_ [_ [Hbounds _]]].
      eapply Forall_Znth_elim; [exact Hbounds | lia]. }
    Left. Exists tags_now.
    msat_manual_entailer_with ltac:(lia).
  - assert (Htople : top <= Zlength tagged_now).
    { unfold removable_rollback_inv in Hrollback. tauto. }
    assert (Htopeq : top = Zlength tagged_now) by lia.
    Right. Exists tags_now.
    msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_solver_lit_removable_entail_wit_10_1 : solver_lit_removable_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( top = Zlength (ms_tagged M0) ) as Htop.
  bind_fact ( lits = clause_lits_addr c ) as Hlits.
  bind_fact ( analysis_tags_exact lrm_n tags_scan tagged_scan ) as Htags.
  bind_fact ( removable_reason_scan_inv lrm_n M0 l minl (ms_tagged M0) done_scan
    stack_scan tags_scan tagged_scan Cnext v c i ) as Hscan.
  replace (i - 0) with i in * by lia.
  replace (retval_2 - 0) with retval_2 in * by lia.
  assert (Hdfs : removable_dfs_loop_inv lrm_n M0 l minl
    (ms_tagged M0) tags_scan tagged_scan (v :: stack_scan) done_scan)
    by (unfold removable_reason_scan_inv in Hscan; tauto).
  assert (Hrollback : removable_rollback_inv lrm_n top top (ms_tagged M0)
    (ms_tags M0) tags_scan tagged_scan tags_scan)
    by (eapply removable_rollback_start__lit_removable; eauto).
  assert (Htop0 : 0 <= top) by (rewrite Htop; apply Zlength_nonneg).
  assert (Hundef :
    ((&( "v")) # Int |-> retval_2) ** ((&( "i")) # Int |-> i) **
    ((&( "v")) # Int |-> v) ** ((&( "reasons")) # Ptr |-> reasons_ptr) **
    ((&( "levels")) # Ptr |-> levels_ptr) |--
    ((&( "v")) # Int |->_) ** ((&( "i")) # Int |->_) **
    ((&( "v")) # Int |->_) ** ((&( "reasons")) # Ptr |->_) **
    ((&( "levels")) # Ptr |->_))
    by (sep_apply (store_int_undef_store_int (&( "v")) retval_2);
        sep_apply (store_int_undef_store_int (&( "i")) i);
        sep_apply (store_int_undef_store_int (&( "v")) v);
        sep_apply (store_ptr_undef_store_ptr (&( "reasons")) reasons_ptr);
        sep_apply (store_ptr_undef_store_ptr (&( "levels")) levels_ptr);
        cancel).
  sep_apply Hundef.
  rewrite Hlits.
  destruct (Z_lt_ge_dec top (Zlength tagged_scan)) as [Hlt | Hge].
  - assert (Htagvar : 0 <= Znth top tagged_scan 0 < lrm_n)
      by (unfold analysis_tags_exact in Htags;
          destruct Htags as [_ [_ [Hbounds _]]];
          eapply Forall_Znth_elim; [exact Hbounds | lia]).
    Left. Exists tags_scan.
    msat_manual_entailer_with ltac:(lia).
  - assert (Htople : top <= Zlength tagged_scan)
      by (unfold removable_rollback_inv in Hrollback; tauto).
    assert (Htopeq : top = Zlength tagged_scan) by lia.
    Right. Exists tags_scan.
    msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_solver_lit_removable_partial_solve_wit_11_pure : solver_lit_removable_partial_solve_wit_11_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_lit_var_parity_bounds l.
Qed.


Lemma proof_of_solver_lit_removable_which_implies_wit_3 : solver_lit_removable_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst v.
  bind_fact ( removable_dfs_loop_inv lrm_n M0 l minl (ms_tagged M0) tags_now tagged_now stack_now done ) as
    H_removable_dfs_loop_inv.
  bind_fact ( analysis_cancel_ready lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus ) as H_analysis_cancel_ready.
  bind_fact ( 0 < Zlength stack_now ) as H_Zlength.
  destruct (removable_dfs_last_reason__lit_removable
    lrm_n M0 l minl (ms_tagged M0) tags_now tagged_now stack_now done
    H_removable_dfs_loop_inv H_Zlength) as [Cnext Htarget].
  destruct (analysis_cancel_ready_reason_core
    lrm_n lrm_F lrm_A_arr lrm_K M0 lrm_focus H_analysis_cancel_ready) as [Hsize _].
  pose proof Htarget as Hrange.
  unfold reason_target_wf in Hrange.
  destruct Hrange as [Hvrange [_ [Hnonzero _]]].
  Exists Cnext. unfold removable_reason_focus.
  msat_manual_entailer_with ltac:(lia).
Qed.


