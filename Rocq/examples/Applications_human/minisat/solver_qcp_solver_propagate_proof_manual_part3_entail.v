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

Lemma proof_of_solver_propagate_entail_wit_5_2_scan_move : solver_propagate_entail_wit_5_2_scan_move.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HMs : msolver_propagation_scan_begin Mentry (ms_simpdb_props Mscan)
      (stats_propagations (ms_stats Mscan)) = Mscan) by congruence.
  rewrite HMs.
  assert (Hlen_tecm : Zlength tagged_enqueue_conflict_memory = Zlength watch_memory).
  { match goal with
    | H1 : tagged_enqueue_conflict_memory = replace_Znth _ _ ?tm,
      H2 : ?tm = replace_Znth _ _ watch_memory |- _ =>
        rewrite H1, Zlength_replace_Znth, H2, Zlength_replace_Znth; reflexivity
    end. }
  assert (Hlen_ws : Zlength watch_memory = Zlength source_words) by lia.
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words)
    tagged_enqueue_conflict_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin tagged_enqueue_conflict_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  unfold stats_propagations, stats_inspects in *.
  lazymatch goal with
  | Hrv : retval_2 = tag_lit _ |- _ => repeat rewrite replace_Znth_Znth in Hrv
  end.
  subst retval_2. subst retval_3. subst retval_4. subst scan_current.
  lazymatch goal with
  | Hsem0 : solver_propagation_scan_semantics ?n ?F ?A ?K ?M ?p ?cfl ?kept ?rst,
    Hphysical0 : propagation_watch_scan_physical
                  ?source ?kept2 ?moved ?rst2 ?grb ?memory ?i0 ?j0,
    Hlt0 : ii < Zlength ?source2 |- _ =>
      pose proof Hsem0 as Hsem_finish;
      pose proof Hphysical0 as Hphysical_finish;
      pose proof Hlt0 as Hlt_finish
  end.
  assert (Hconfl0 : confl = 0).
  { unfold solver_propagation_scan_semantics in Hsem_finish.
    destruct Hsem_finish as [[Hzero _] | [_ [Hrest0 _]]].
    - exact Hzero.
    - subst rest.
      unfold propagation_watch_scan_physical in Hphysical_finish.
      destruct Hphysical_finish as [_ [Hmemory [_ [Hprefix Hlength]]]].
      rewrite app_nil_r in Hmemory.
      rewrite Hmemory, Hprefix in Hlength.
      rewrite <- Hlength in Hlt_finish.
      exfalso.
      exact (Z.lt_irrefl ii Hlt_finish). }
  subst confl.
  lazymatch goal with
  | Hsem0 : solver_propagation_scan_semantics ?n ?F ?A ?K ?M ?p 0 ?kept ?rst,
    Hphysical0 : propagation_watch_scan_physical
                  ?source ?kept2 ?moved ?rst2 ?grb ?memory ?i0 ?j0,
    Hupdate0 : ?tecm = replace_Znth ii (Znth ii tagged_memory 0) tagged_memory,
    Htag0 : tagged_memory = replace_Znth jj (Znth ii tagged_memory 0) ?wm,
    Hwatch0 : ?wm = raw_prefix ++ Znth ii tagged_memory 0 :: raw_suffix,
    Hrawlen0 : Zlength raw_prefix = ii,
    Hretval60 : retval_6 = lit_neg_c ?lp |- _ =>
      pose proof Hsem0 as Hsem;
      pose proof Hphysical0 as Hphysical;
      pose proof Hupdate0 as Hupdate;
      pose proof Htag0 as Htag;
      pose proof Hwatch0 as Hwatch;
      pose proof Hrawlen0 as Hrawlen;
      pose proof Hretval60 as Hretval6
  end.
  pose proof Hsem as Hsem_arm.
  unfold solver_propagation_scan_semantics in Hsem_arm.
  destruct Hsem_arm as [Hlive | Hconflict].
  - destruct Hlive as
      [_ [Hweak [Hprop_level [Hheap_ready
         [Hheap_covers [Hreasonless [Hcurrent_level Hscan_tail]]]]]]].
    pose proof Hphysical as Hphysical_live.
    unfold propagation_watch_scan_physical in Hphysical_live.
    destruct Hphysical_live as
      [Hscan_inv [Hmemory [Hkept_len [Hprefix_len Hmemory_len]]]].
    assert (Hii0 : 0 <= ii) by (rewrite <- Hprefix_len; apply Zlength_nonneg).
    assert (Hjj0 : 0 <= jj) by (rewrite <- Hkept_len; apply Zlength_nonneg).
    assert (Hjjii : jj <= ii).
    { rewrite <- Hkept_len, <- Hprefix_len, Zlength_app.
      pose proof (Zlength_nonneg garbage).
      lia. }
    assert (Hconcat :
      raw_prefix ++ Znth ii tagged_memory 0 :: raw_suffix =
        (retained ++ garbage) ++ rest)
      by (rewrite <- Hwatch; rewrite Hmemory, app_assoc; reflexivity).
    assert (Hrest : rest = Znth ii tagged_memory 0 :: raw_suffix).
    { apply app_eq_app in Hconcat as [[m [Hm Htail]] | [m [Hm Htail]]].
      - assert (HZ : Zlength m = 0).
        { rewrite Hm in Hrawlen.
          rewrite Zlength_app, Hprefix_len in Hrawlen.
          lia. }
        destruct m as [|a m].
        + exact Htail.
        + exfalso.
          rewrite Zlength_cons in HZ.
          pose proof (Zlength_nonneg m).
          lia.
      - assert (HZ : Zlength m = 0).
        { rewrite Hm in Hprefix_len.
          rewrite Zlength_app, Hrawlen in Hprefix_len.
          lia. }
        destruct m as [|a m].
        + symmetry.
          simpl in Htail.
          exact Htail.
        + exfalso.
          rewrite Zlength_cons in HZ.
          pose proof (Zlength_nonneg m).
          lia. }
    cancel.
    Exists (clause_lits_addr (ms_binary Mscan)).
    rewrite Hretval6.
    lazymatch goal with
    | Hptr : ?returned = clause_lits_addr (ms_binary Mscan) |- _ => subst returned
    end.
    rewrite ?Z.mul_0_l, ?Z.mul_1_l, ?Z.add_0_r.
    split_pure_spatial.
    + msat_cancel_sound.
      lazymatch goal with
      | |- ?A |-- ?B => unify A B; change (A |-- A)
      end.
      cancel.
    + split_pures; dump_pre_spatial; try solve [auto | int_auto].
      * unfold propagation_binary_conflict_scan_ready.
        split; [assumption |].
        split; [exact Hheap_covers |].
        split; [exact Hreasonless |].
        split; [exact Hcurrent_level |].
        split; [assumption |].
        split; [assumption |].
        lia.
      * rewrite Hupdate.
        rewrite replace_Znth_Znth.
        exact Htag.
      * rewrite Hupdate.
        rewrite replace_Znth_Znth.
        reflexivity.
  - destruct Hconflict as [Hnonzero _].
    exfalso.
    apply Hnonzero.
    reflexivity.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_3_scan_move : solver_propagate_entail_wit_12_3_scan_move.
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



Lemma proof_of_solver_propagate_entail_wit_20_1_real_satisfied : solver_propagate_entail_wit_20_1_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_24_real_satisfied : solver_propagate_entail_wit_20_24_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_21_unit_success : solver_propagate_entail_wit_21_unit_success.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename PreH1 into H_db_pair_lits_update.
  rename PreH4 into H_propagation_unit_success_transitio.
  rename PreH6 into H_propagation_scan_keep_step.
  rename PreH18 into H_msolver_seed_shadow.
  rename PreH19 into H_propagation_caller_frame.
  rename PreH20 into H_propagation_scan_frontier.
  rename PreH21 into H_solver_propagation_scan_semantics.
  rename PreH27 into H_confl.
  rename PreH38 into H_candidate_post_memory.
  rename PreH40 into H_logical_words.
  unfold enqueue_post_at.
  Intros qtail_after assigns_after levels_after reasons_after trail_after.
  unfold enqueue_state_at.
  Intros rsn_route trl_route.
  rename H into Henq.
  unfold propagation_unit_success_transition in H_propagation_unit_success_transitio.
  cbn in H_propagation_unit_success_transitio.
  destruct H_propagation_unit_success_transitio as [HMroute Hsem].
  pose proof HMroute as HMroute_original.
  unfold propagation_scan_keep_step in H_propagation_scan_keep_step.
  destruct H_propagation_scan_keep_step as [Hrest [Hretained [Hmemory Hphysical]]].
  assert (Hphysical_route : propagation_watch_scan_physical source_words
      retained_route moved rest_route garbage_route memory_route
      (ii + 1) (jj + 1)) by exact Hphysical.
  assert (Hmemory_length : Zlength memory_route = Zlength source_words).
  { unfold propagation_watch_scan_physical in Hphysical_route. intuition. }
  assert (Hlogical : logical_words = retained_route ++ rest_route).
  { rewrite H_logical_words, Hretained, Hrest. rewrite <- app_assoc. reflexivity. }
  assert (Hsem_confl : solver_propagation_scan_semantics n F A_arr K
      Mroute p confl retained_route rest_route).
  { rewrite H_confl. exact Hsem. }
  assert (Hreuse_confl : minisat_propagation_reuse_scan M0 Mroute p confl rest_route).
  { rewrite H_confl. assumption. }
  destruct (msat_propagate_scan_live_core n F A_arr K Mroute p
    retained_route rest_route Hsem) as [Hshape_route _].
  destruct (msat_propagate_scan_live_core n F A_arr K Mscan p retained rest
    H_solver_propagation_scan_semantics) as [Hshape_scan Hwf_scan].
  assert (Htrail_len : Zlength (mt_trail (ms_core Mscan)) = ms_qtail Mscan)
    by (unfold solver_shape in Hshape_scan; intuition).
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words)
    (replace_Znth jj scan_current candidate_post_memory)).
  sep_apply (Vecp.rep_ptr_intro ws begin
    (replace_Znth jj scan_current candidate_post_memory) cap
    (Zlength candidate_post_memory) (Zlength source_words)
    (Zlength candidate_post_memory)).
  2: { rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg candidate_post_memory); first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg candidate_post_memory); first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg candidate_post_memory); first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg candidate_post_memory); first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg candidate_post_memory); first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg candidate_post_memory); first [lia | vec_buf_solve]. }
  unfold enqueue_transition in Henq.
  destruct Henq as [Hsame | [Hconflict | Hfresh]].
  - destruct Hsame as
      [Hassigned [_ [Hassigns [Hlevels [Hreasons [Htrail Hqtail]]]]]].
    assert (Hnonzero :
      Znth (lit_var_c watch0) (mt_assigns (ms_core Mscan)) 0 <> 0)
      by (pose proof (lit_sig_nonzero watch0); congruence).
    assert (Htest :
      (Znth (lit_var_c watch0) (mt_assigns (ms_core Mscan)) 0 =? 0)%Z
      = false) by (apply Z.eqb_neq; exact Hnonzero).
    msat_propagate_enqueue_route_shape Htest HMroute assigns_after
      levels_after reasons_after trail_after qtail_after.
    assert (Hfrontier_route : propagation_scan_frontier Mentry Mroute p).
    { rewrite HMroute.
      unfold propagation_scan_frontier in H_propagation_scan_frontier |- *.
      cbn.
      exact H_propagation_scan_frontier. }
    msat_propagate_unit_route_facts HMroute HMroute_original
      H_msolver_seed_shadow H_propagation_caller_frame H_db_pair_lits_update
      Mroute Mscan M0 s.
    Left.
    Exists Mroute memory_route logical_words scan_wm retained_route moved rest_route garbage_route (ii + 1) (jj + 1) prop_count simp_count rsn_route levels_entry trl_route Mentry source_words.
    split_pure_spatial.
    + rewrite H_candidate_post_memory, Hmemory; msat_cancel_sound.
      rewrite HMroute; cbn; msat_cancel_sound.
      unfold solver_propagation_scan_core_at; cbn.
      unfold PtrArray.seg, stats_propagate_scan; msat_cancel_sound.
      fold (stats_inspects (ms_stats Mscan)).
      rewrite <- HMroute, Hbinary, Hframe; msat_cancel_sound.
      unfold stats_inspects.
      lazymatch goal with
      | |- ?A |-- ?B => unify A B; change (A |-- A)
      end; cancel.
    + msat_propagate_unit_pure_close Hshape_route Hseed_route Hcaller_route
        Hfrontier_route Hsem_confl Hphysical_route Hlogical Hmemory_length
        HMroute.
  - destruct Hconflict as [_ [_ [Hret _]]]. lia.
  - destruct Hfresh as
      [Hzero [_ [Hassigns [Hlevels [Hreasons [Htrail Hqtail]]]]]].
    assert (Htest :
      (Znth (lit_var_c watch0) (mt_assigns (ms_core Mscan)) 0 =? 0)%Z
      = true) by (apply Z.eqb_eq; exact Hzero).
    assert (Hfrontier_route : propagation_scan_frontier Mentry Mroute p).
    { eapply msat_propagate_scan_frontier_push.
      - exact Hwf_scan.
      - exact Htrail_len.
      - exact Hzero.
      - exact HMroute_original.
      - exact H_propagation_scan_frontier. }
    msat_propagate_enqueue_route_shape Htest HMroute assigns_after
      levels_after reasons_after trail_after qtail_after.
    msat_propagate_unit_route_facts HMroute HMroute_original
      H_msolver_seed_shadow H_propagation_caller_frame H_db_pair_lits_update
      Mroute Mscan M0 s.
    Left.
    Exists Mroute memory_route logical_words scan_wm retained_route moved rest_route garbage_route (ii + 1) (jj + 1) prop_count simp_count rsn_route levels_entry trl_route Mentry source_words.
    split_pure_spatial.
    + rewrite H_candidate_post_memory, Hmemory; msat_cancel_sound.
      rewrite HMroute; cbn; msat_cancel_sound.
      unfold solver_propagation_scan_core_at; cbn.
      unfold CharArray.seg, IntArray.seg, PtrArray.seg, stats_propagate_scan.
      unfold replace_Znth; msat_cancel_sound.
      fold (stats_inspects (ms_stats Mscan)).
      rewrite <- HMroute, Hbinary, Hframe; msat_cancel_sound.
      unfold stats_inspects.
      lazymatch goal with
      | |- ?A |-- ?B => unify A B; change (A |-- A)
      end; cancel.
    + msat_propagate_unit_pure_close Hshape_route Hseed_route Hcaller_route
        Hfrontier_route Hsem_confl Hphysical_route Hlogical Hmemory_length
        HMroute.
Qed.
