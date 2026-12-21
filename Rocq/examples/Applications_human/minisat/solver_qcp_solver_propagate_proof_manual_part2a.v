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

Lemma proof_of_solver_propagate_which_implies_wit_36 : solver_propagate_which_implies_wit_36.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.



Lemma proof_of_solver_propagate_which_implies_wit_50 : solver_propagate_which_implies_wit_50.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  bind_fact ( solver_propagation_scan_semantics n F A_arr K Mscan p 0 retained rest ) as
      H_solver_propagation_scan_semantics.
  bind_fact (minisat_propagation_reuse_scan M0 Mscan p 0 rest) as Hreuse_entry.
  bind_fact ( propagation_replacement_scan_inv n Mscan false_lit (propagation_normalized_clause watch0 false_lit
      clause_contents) (Zlength (propagation_normalized_clause watch0 false_lit clause_contents)) ) as
      H_propagation_replacement_scan_inv.
  bind_fact ( false_lit = lit_neg_c p ) as H_false_lit.
  bind_fact ( clause_lits_pointer scan_current lits ) as H_clause_lits_pointer.
  bind_fact ( real_watch_pair p clause_contents ) as H_real_watch_pair.
  bind_fact ( watch0 + false_lit = Znth 0 clause_contents 0 + Znth 1 clause_contents 0 ) as H_watch0.
  bind_fact ( simp_count = ms_simpdb_props Mscan ) as H_simp_count.
  bind_fact ( prop_count = Znth 2 (ms_stats Mscan) 0 ) as H_prop_count.
  unfold clause_db_pair_frame, enqueue_post_at, enqueue_state_at.
  Intros is_learnt qtail' assigns' levels' reasons' trail' rsn trl.
  unfold enqueue_transition in H; cbn in H.
  destruct H as [Hsame | Hrest].
  - destruct Hsame as [_ [Hret _]]. lia.
  - destruct Hrest as [Hconflict | Hfresh].
    2: { destruct Hfresh as [_ [Hret _]]; lia. }
    destruct Hconflict as
      [Hassigned [Hnotsig [Hret
        [Hassigns [Hlevels [Hreasons [Htrail Hqtail]]]]]]].
    subst conflict_ret assigns' levels' reasons' trail' qtail'.
    pose proof H_solver_propagation_scan_semantics as H_scan_arms.
    destruct H_scan_arms as [Hlive | Hdead].
    2: { destruct Hdead as [Hzero _]; lia. }
    destruct Hlive as
      [_ [Hweak [Hprop [Hheapready [Hheapcovers [Hreasonless
        [Hlevel [Hp [Hprocessed [Hfrontier Hscan]]]]]]]]]].
    unfold clause_db_pair_remainder at 1. Split.
    + Intros co pre post.
      destruct H as [Hprob [Hlits Hlearnt]].
      assert (Hdbwf : db_wf n (msolver_db Mscan)).
      { msat_propagate_project_weak_field Hweak K (@msw_db_wf)
          (@msa_db_wf). }
      assert (Hin : In (scan_current, co) (msolver_db Mscan)).
      { unfold msolver_db. apply in_or_app. left.
        rewrite Hprob. apply in_or_app. right. simpl. auto. }
      destruct (msat_propagate_unit_conflict_scan_shape n F A_arr K Mscan co
          scan_current p watch0 false_lit
          clause_contents Hweak Hdbwf Hin Hlits Hassigned Hnotsig
          H_propagation_replacement_scan_inv H_false_lit H_real_watch_pair
          H_watch0)
        as [a0 [a1 [tail [Hcontents [Hlen [Hall [Hnodup [Hnew_eq [Htail
           [Hperm [Hwatchcases [Hnew_false [Hno_reason_ptr
           Hentry_perm]]]]]]]]]]]]].
      rewrite Hcontents in Hlits. subst clause_contents.
      set (new_lits := watch0 :: false_lit :: tail).
      set (co_new := clause_obj_with_lits co new_lits).
      set (prob_route := pre ++ (scan_current, co_new) :: post).
      set (Mroute := msolver_propagation_db_wmap_update Mscan prob_route
        (ms_learnt Mscan) (ms_wm Mscan)).
      pose proof (msat_propagate_unit_conflict_prob_ready n F A_arr K Mscan co pre
        post scan_current p watch0 false_lit a0 a1 tail retained rest
        H_solver_propagation_scan_semantics
        Hdbwf Hin Hlits Hprob Hlen Hall Hnodup Hperm Hnew_false H_false_lit
        Hno_reason_ptr Hentry_perm Hwatchcases Hnew_eq) as Hready.
      pose proof (proj1 Hready) as Hupdate_normalized.
      assert (Hreuse_normalized : minisat_propagation_reuse_scan M0 Mroute p 0 rest).
      { unfold Mroute.
        eapply (minisat_propagation_reuse_normalize__api_reentry
          M0 Mscan p 0 rest scan_current a0 a1 tail watch0).
        - rewrite <- H_false_lit. exact Hupdate_normalized.
        - rewrite <- H_false_lit. exact Hwatchcases.
        - exact Hreuse_entry. }
      destruct (db_pair_lits_update_selected_owner__propagate_dbu
        _ _ _ _ _ _ _ Hupdate_normalized) as [selected [Hselected Hselected_words]].
      assert (Hselected_false : clause_false
        (assigns_pv (mt_assigns (ms_core Mroute))) (denote_obj selected)).
      { unfold denote_obj. rewrite Hselected_words, Hnew_eq.
        apply lits_denote_false_iff; [|exact Hnew_false].
        apply Forall_forall. intros word Hword.
        assert (Holdword : In word (a0 :: a1 :: tail)).
        { eapply Permutation_in; [exact Hperm|exact Hword]. }
        pose proof Hall as Hwords_wf. rewrite Forall_forall in Hwords_wf.
        specialize (Hwords_wf word Holdword). destruct Hwords_wf. lia. }
      assert (Hreuse_conflict : minisat_propagation_reuse_scan
        M0 Mroute p scan_current nil).
      { eapply minisat_propagation_reuse_resident_conflict__api_reentry;
          [exact Hreuse_normalized| |exact Hselected|exact Hselected_false].
        pose proof (db_wf_ptr_pos n (msolver_db Mscan) scan_current co Hdbwf Hin). lia. }
      Exists prob_route (ms_learnt Mscan) Mroute.
      split_pure_spatial.
      * unfold prob_route.
        lazymatch goal with
        | |- _ |-- ?T =>
            lazymatch T with
            | context C [clause_db_rep (pre ++ (scan_current, co_new) :: post)] =>
                let T' := context C [clause_db_rep pre ** clause_db_rep ((scan_current, co_new) :: post)] in
                assert (Hcut : T' |-- T)
            end
        end.
        { sep_apply (clause_db_rep_app_intro pre ((scan_current, co_new) :: post)). cancel. }
        sep_apply_r_atomic Hcut. clear Hcut.
        rewrite clause_db_rep_cons.
        rewrite Htail.
        unfold MiniSatClause.rep, co_new, clause_obj_with_lits,
          new_lits; cbn [fst snd co_learnt co_lits].
        rewrite Hlearnt.
        repeat lazymatch goal with
          | |- ?L |-- _ =>
              lazymatch L with
              | context [IntArray.seg ?x ?lo ?hi (?a :: ?l)] =>
                  sep_apply_l_atomic (IntArray.seg_unfold x lo hi l a)
              end
          end.
        do 2 (Intros; lazymatch goal with
          | |- _ |-- ?T =>
              lazymatch T with
              | context C [IntArray.seg ?x ?lo ?hi (?a :: ?l)] =>
                  lazymatch type of (IntArray.seg_unfold x lo hi l a) with
                  | _ --||-- ?U =>
                      let T' := context C [U] in
                      let Hc := fresh "Hcut" in
                      assert (Hc : T' |-- T)
                        by (Intros; split_pure_spatial;
                            [ sep_apply (proj2 (IntArray.seg_unfold x lo hi l a)); cancel
                            | dump_pre_spatial; first [assumption | tauto] ]);
                      sep_apply_r_atomic Hc; clear Hc
                  end
              end
          end).
        repeat (Intros; lazymatch goal with
          | |- _ |-- ?T =>
              lazymatch T with
              | context C [IntArray.seg ?x ?lo ?hi (?a :: ?l)] =>
                  lazymatch type of (IntArray.seg_unfold x lo hi l a) with
                  | _ --||-- ?U =>
                      let T' := context C [U] in
                      let Hc := fresh "Hcut" in
                      assert (Hc : T' |-- T)
                        by (Intros; split_pure_spatial;
                            [ sep_apply (proj2 (IntArray.seg_unfold x lo hi l a)); cancel
                            | dump_pre_spatial; first [assumption | tauto] ]);
                      sep_apply_r_atomic Hc; clear Hc
                  end
              end
          end).
        unfold clause_lits_pointer in H_clause_lits_pointer. subst lits.
        subst Mroute.
        unfold solver_propagation_nonwatch_rest_at.
        Exists rsn trl.
        rewrite (msat_propagate_unit_conflict_binary_rep Mscan prob_route
          (ms_learnt Mscan) (ms_wm Mscan)).
        rewrite (msat_propagate_unit_conflict_frame_eq s Mscan prob_route
          (ms_learnt Mscan) (ms_wm Mscan)
          (msat_propagate_unit_conflict_keys_replace pre post scan_current co
            co_new _ Hprob) eq_refl).
        unfold msolver_propagation_db_wmap_update,
          msolver_propagation_overlay, msolver_propagation_update; cbn -[ptr_size_Z].
        rewrite H_simp_count, H_prop_count.
        msat_propagate_unit_conflict_route_close Mscan Hdbwf Hin.
      * split_pures; apply derivable1s_coq_prop_r; try exact Hready; try exact Hreuse_conflict;
          cbn [Mroute msolver_propagation_db_wmap_update msolver_propagation_overlay msolver_propagation_update ]; try assumption; try reflexivity.
    + Intros co pre post.
      destruct H as [Hlearnt_split [Hlits Hlearnt]].
      assert (Hdbwf : db_wf n (msolver_db Mscan)).
      { msat_propagate_project_weak_field Hweak K (@msw_db_wf)
          (@msa_db_wf). }
      assert (Hin : In (scan_current, co) (msolver_db Mscan)).
      { unfold msolver_db. apply in_or_app. right.
        rewrite Hlearnt_split. apply in_or_app. right. simpl. auto. }
      destruct (msat_propagate_unit_conflict_scan_shape n F A_arr K Mscan co
          scan_current p watch0 false_lit
          clause_contents Hweak Hdbwf Hin Hlits Hassigned Hnotsig
          H_propagation_replacement_scan_inv H_false_lit H_real_watch_pair
          H_watch0)
        as [a0 [a1 [tail [Hcontents [Hlen [Hall [Hnodup [Hnew_eq [Htail
           [Hperm [Hwatchcases [Hnew_false [Hno_reason_ptr
           Hentry_perm]]]]]]]]]]]]].
      rewrite Hcontents in Hlits. subst clause_contents.
      set (new_lits := watch0 :: false_lit :: tail).
      set (co_new := clause_obj_with_lits co new_lits).
      set (learnt_route := pre ++ (scan_current, co_new) :: post).
      set (Mroute := msolver_propagation_db_wmap_update Mscan (ms_prob Mscan)
        learnt_route (ms_wm Mscan)).
      pose proof (msat_propagate_unit_conflict_learnt_ready n F A_arr K Mscan co
        pre post scan_current p watch0 false_lit a0 a1 tail retained rest
        H_solver_propagation_scan_semantics
        Hdbwf Hin Hlits Hlearnt_split Hlen Hall Hnodup Hperm Hnew_false
        H_false_lit Hno_reason_ptr Hentry_perm Hwatchcases Hnew_eq) as Hready.
      pose proof (proj1 Hready) as Hupdate_normalized.
      assert (Hreuse_normalized : minisat_propagation_reuse_scan M0 Mroute p 0 rest).
      { unfold Mroute.
        eapply (minisat_propagation_reuse_normalize__api_reentry
          M0 Mscan p 0 rest scan_current a0 a1 tail watch0).
        - rewrite <- H_false_lit. exact Hupdate_normalized.
        - rewrite <- H_false_lit. exact Hwatchcases.
        - exact Hreuse_entry. }
      destruct (db_pair_lits_update_selected_owner__propagate_dbu
        _ _ _ _ _ _ _ Hupdate_normalized) as [selected [Hselected Hselected_words]].
      assert (Hselected_false : clause_false
        (assigns_pv (mt_assigns (ms_core Mroute))) (denote_obj selected)).
      { unfold denote_obj. rewrite Hselected_words, Hnew_eq.
        apply lits_denote_false_iff; [|exact Hnew_false].
        apply Forall_forall. intros word Hword.
        assert (Holdword : In word (a0 :: a1 :: tail)).
        { eapply Permutation_in; [exact Hperm|exact Hword]. }
        pose proof Hall as Hwords_wf. rewrite Forall_forall in Hwords_wf.
        specialize (Hwords_wf word Holdword). destruct Hwords_wf. lia. }
      assert (Hreuse_conflict : minisat_propagation_reuse_scan
        M0 Mroute p scan_current nil).
      { eapply minisat_propagation_reuse_resident_conflict__api_reentry;
          [exact Hreuse_normalized| |exact Hselected|exact Hselected_false].
        pose proof (db_wf_ptr_pos n (msolver_db Mscan) scan_current co Hdbwf Hin). lia. }
      Exists (ms_prob Mscan) learnt_route Mroute.
      split_pure_spatial.
      * unfold learnt_route.
        lazymatch goal with
        | |- _ |-- ?T =>
            lazymatch T with
            | context C [clause_db_rep (pre ++ (scan_current, co_new) :: post)] =>
                let T' := context C [clause_db_rep pre ** clause_db_rep ((scan_current, co_new) :: post)] in
                assert (Hcut : T' |-- T)
            end
        end.
        { sep_apply (clause_db_rep_app_intro pre ((scan_current, co_new) :: post)). cancel. }
        sep_apply_r_atomic Hcut. clear Hcut.
        rewrite clause_db_rep_cons.
        rewrite Htail.
        unfold MiniSatClause.rep, co_new, clause_obj_with_lits,
          new_lits; cbn [fst snd co_learnt co_lits].
        rewrite Hlearnt.
        repeat lazymatch goal with
          | |- ?L |-- _ =>
              lazymatch L with
              | context [IntArray.seg ?x ?lo ?hi (?a :: ?l)] =>
                  sep_apply_l_atomic (IntArray.seg_unfold x lo hi l a)
              end
          end.
        do 2 (Intros; lazymatch goal with
          | |- _ |-- ?T =>
              lazymatch T with
              | context C [IntArray.seg ?x ?lo ?hi (?a :: ?l)] =>
                  lazymatch type of (IntArray.seg_unfold x lo hi l a) with
                  | _ --||-- ?U =>
                      let T' := context C [U] in
                      let Hc := fresh "Hcut" in
                      assert (Hc : T' |-- T)
                        by (Intros; split_pure_spatial;
                            [ sep_apply (proj2 (IntArray.seg_unfold x lo hi l a)); cancel
                            | dump_pre_spatial; first [assumption | tauto] ]);
                      sep_apply_r_atomic Hc; clear Hc
                  end
              end
          end).
        repeat (Intros; lazymatch goal with
          | |- _ |-- ?T =>
              lazymatch T with
              | context C [IntArray.seg ?x ?lo ?hi (?a :: ?l)] =>
                  lazymatch type of (IntArray.seg_unfold x lo hi l a) with
                  | _ --||-- ?U =>
                      let T' := context C [U] in
                      let Hc := fresh "Hcut" in
                      assert (Hc : T' |-- T)
                        by (Intros; split_pure_spatial;
                            [ sep_apply (proj2 (IntArray.seg_unfold x lo hi l a)); cancel
                            | dump_pre_spatial; first [assumption | tauto] ]);
                      sep_apply_r_atomic Hc; clear Hc
                  end
              end
          end).
        unfold clause_lits_pointer in H_clause_lits_pointer. subst lits.
        subst Mroute.
        unfold solver_propagation_nonwatch_rest_at.
        Exists rsn trl.
        rewrite (msat_propagate_unit_conflict_binary_rep Mscan (ms_prob Mscan)
          learnt_route (ms_wm Mscan)).
        rewrite (msat_propagate_unit_conflict_frame_eq s Mscan (ms_prob Mscan)
          learnt_route (ms_wm Mscan) eq_refl
          (msat_propagate_unit_conflict_keys_replace pre post scan_current co
            co_new _ Hlearnt_split)).
        unfold msolver_propagation_db_wmap_update,
          msolver_propagation_overlay, msolver_propagation_update; cbn -[ptr_size_Z].
        rewrite H_simp_count, H_prop_count.
        msat_propagate_unit_conflict_route_close Mscan Hdbwf Hin.
      * split_pures; apply derivable1s_coq_prop_r; try exact Hready; try exact Hreuse_conflict;
          cbn [Mroute msolver_propagation_db_wmap_update msolver_propagation_overlay msolver_propagation_update ]; try assumption; try reflexivity.
Qed.


Lemma proof_of_solver_propagate_entail_wit_2_2 : solver_propagate_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_propagate_scan_begin trl rsn retval_3.
Qed.



Lemma proof_of_solver_propagate_entail_wit_6_2_scan_same : solver_propagate_entail_wit_6_2_scan_same.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmsc : msolver_propagation_scan_begin Mentry (ms_simpdb_props Mscan)
      (stats_propagations (ms_stats Mscan)) = Mscan)
    by (rewrite <- PreH54, <- PreH55; symmetry; exact PreH53).
  rewrite Hmsc.
  assert (Hlen_tecm : Zlength tagged_enqueue_conflict_memory = Zlength source_words)
    by (rewrite PreH6, PreH14, !Zlength_replace_Znth; exact PreH46).
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words)
    tagged_enqueue_conflict_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin tagged_enqueue_conflict_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { first [lia | assumption]. }
  2: { first [lia | assumption]. }
  2: { first [lia | assumption]. }
  2: { first [lia | assumption]. }
  2: { first [lia | assumption]. }
  2: { first [lia | assumption]. }
  unfold stats_propagations, stats_inspects in *.
  lazymatch goal with
  | Hrv : retval_2 = tag_lit _ |- _ => repeat rewrite replace_Znth_Znth in Hrv
  end;
  subst retval_2;
  subst retval_3;
  subst retval_4;
  subst scan_current;
  lazymatch goal with
  | Hsem : solver_propagation_scan_semantics
             ?n ?F ?A ?K ?M ?p ?cfl ?kept ?rst,
    Hphysical : propagation_watch_scan_physical
                  ?source ?kept2 ?moved ?rst2 ?grb ?memory ?i0 ?j0,
    Hlt : ii < Zlength ?source2 |- _ =>
      assert (Hconfl0 : confl = 0)
        by (unfold solver_propagation_scan_semantics in Hsem;
            destruct Hsem as [[Hzero _] | [_ [Hrest0 _]]];
            [ exact Hzero
            | subst rest;
              unfold propagation_watch_scan_physical in Hphysical;
              destruct Hphysical as [_ [Hmemory [_ [Hprefix Hlength]]]];
              rewrite app_nil_r in Hmemory;
              rewrite Hmemory, Hprefix in Hlength;
              rewrite <- Hlength in Hlt;
              exfalso; exact (Z.lt_irrefl ii Hlt) ])
  end;
  subst confl;
  lazymatch goal with
  | Hsem : solver_propagation_scan_semantics
             ?n ?F ?A ?K ?M ?p 0 ?kept ?rst,
    Hphysical : propagation_watch_scan_physical
                  ?source ?kept2 ?moved ?rst2 ?grb ?memory ?i0 ?j0,
    Hupdate : ?tecm = replace_Znth ii (Znth ii tagged_memory 0) tagged_memory,
    Htag : tagged_memory = replace_Znth jj (Znth ii tagged_memory 0) ?wm,
    Hwatch : ?wm = raw_prefix ++ Znth ii tagged_memory 0 :: raw_suffix,
    Hrawlen : Zlength raw_prefix = ii,
    Hretval6 : retval_6 = lit_neg_c ?lp |- _ =>
      pose proof Hsem as Hsem_arm;
      unfold solver_propagation_scan_semantics in Hsem_arm;
      destruct Hsem_arm as [Hlive | Hconflict];
      [ destruct Hlive as
          [_ [Hweak [Hprop_level [Hheap_ready
             [Hheap_covers [Hreasonless [Hcurrent_level Hscan_tail]]]]]]];
        pose proof Hphysical as Hphysical_live;
        unfold propagation_watch_scan_physical in Hphysical_live;
        destruct Hphysical_live as
          [Hscan_inv [Hmemory [Hkept_len [Hprefix_len Hmemory_len]]]];
        assert (Hii0 : 0 <= ii) by (rewrite <- Hprefix_len; apply Zlength_nonneg);
        assert (Hjj0 : 0 <= jj) by (rewrite <- Hkept_len; apply Zlength_nonneg);
        assert (Hjjii : jj <= ii)
          by (rewrite <- Hkept_len, <- Hprefix_len, Zlength_app;
              pose proof (Zlength_nonneg garbage); lia);
        assert (Hconcat :
          raw_prefix ++ Znth ii tagged_memory 0 :: raw_suffix =
            (retained ++ garbage) ++ rest)
          by (rewrite <- Hwatch; rewrite Hmemory, app_assoc; reflexivity);
        assert (Hrest : rest = Znth ii tagged_memory 0 :: raw_suffix)
          by (apply app_eq_app in Hconcat as [[m [Hm Htail]] | [m [Hm Htail]]];
              [ assert (HZ : Zlength m = 0)
                  by (rewrite Hm in Hrawlen;
                      rewrite Zlength_app, Hprefix_len in Hrawlen; lia);
                destruct m as [|a m];
                [ exact Htail
                | exfalso; rewrite Zlength_cons in HZ;
                  pose proof (Zlength_nonneg m); lia ]
              | assert (HZ : Zlength m = 0)
                  by (rewrite Hm in Hprefix_len;
                      rewrite Zlength_app, Hrawlen in Hprefix_len; lia);
                destruct m as [|a m];
                [ symmetry; simpl in Htail; exact Htail
                | exfalso; rewrite Zlength_cons in HZ;
                  pose proof (Zlength_nonneg m); lia ] ]);
        cancel;
        Exists (clause_lits_addr (ms_binary Mscan));
        rewrite Hretval6;
        lazymatch goal with
        | Hptr : ?returned = clause_lits_addr (ms_binary Mscan) |- _ => subst returned
        end;
        rewrite ?Z.mul_0_l, ?Z.mul_1_l, ?Z.add_0_r;
        split_pure_spatial;
        [ msat_cancel_sound;
          lazymatch goal with
          | |- ?A |-- ?B => unify A B; change (A |-- A)
          end;
          cancel
        | split_pures; dump_pre_spatial; try solve [auto | int_auto];
          [ unfold propagation_binary_conflict_scan_ready;
            split; [assumption|];
            split; [exact Hheap_covers|];
            split; [exact Hreasonless|];
            split; [exact Hcurrent_level|];
            split; [assumption|];
            split; [assumption|];
            lia
          | rewrite Hupdate; rewrite replace_Znth_Znth; exact Htag
          | rewrite Hupdate; rewrite replace_Znth_Znth; reflexivity ] ]
      | destruct Hconflict as [Hnonzero _];
        exfalso; apply Hnonzero; reflexivity ]
  end.
Qed.



Lemma proof_of_solver_propagate_entail_wit_13_scan_same : solver_propagate_entail_wit_13_scan_same.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact ( candidate = Znth (offset - 2) (sublist 2 (Zlength clause_contents) clause_contents) 0 ) as H_candidate.
  bind_fact ( solver_propagation_scan_semantics n F A_arr K Mscan p 0 retained rest ) as
      H_solver_propagation_scan_semantics.
  bind_fact ( propagation_replacement_scan_inv n Mscan false_lit (propagation_normalized_clause watch0 false_lit
      clause_contents) offset ) as H_propagation_replacement_scan_inv.
  assert (Hcandidate' : candidate =
      Znth offset (propagation_normalized_clause watch0 false_lit clause_contents) 0) by
      (rewrite H_candidate; unfold propagation_normalized_clause;
      rewrite Znth_cons by lia;
      rewrite Znth_cons by lia;
      replace (offset - 1 - 1) with (offset - 2) by lia; reflexivity).
  assert (Hrange : 0 <= lit_var_c candidate < ms_size Mscan).
  { destruct H_propagation_replacement_scan_inv as [_ [Hwf _]].
    assert (Hcand : lit_wf_c n candidate) by
      (rewrite Hcandidate'; apply (Forall_Znth_elim Z (lit_wf_c n)
        (propagation_normalized_clause watch0 false_lit clause_contents) 0 offset Hwf);
      unfold propagation_normalized_clause;
      rewrite !Zlength_cons;
      rewrite Zlength_sublist by lia;
      lia).
    unfold solver_propagation_scan_semantics in H_solver_propagation_scan_semantics.
    destruct H_solver_propagation_scan_semantics as [[_ [Hweak _]] | [Hconf _]]; [|lia].
    pose proof (solver_propagation_weak_reason_core n F A_arr K Mscan Hweak) as [Hsize _].
    pose proof (lit_var_c_in_range n candidate Hcand) as Hvar.
    lia. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | lia].
Qed.


Lemma proof_of_solver_propagate_entail_wit_14_scan_same : solver_propagate_entail_wit_14_scan_same.
Proof.
  LLM_pre_process ltac:(idtac).
  Intros.
  pose proof (IntArray.missing_i_merge_to_seg lits 2 offset
    (Zlength clause_contents) candidate
    (sublist 2 (Zlength clause_contents) clause_contents) ltac:(lia)) as Hmerge.
  unfold propagation_int_missing.
  sep_apply Hmerge.
  rewrite PreH9, replace_Znth_Znth.
  Exists (offset + 1) watch0.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_entail_wit_15_1_unit_conflict_copy : solver_propagate_entail_wit_15_1_unit_conflict_copy.
Proof.
  LLM_pre_process ltac:(lia).
  msat_propagate_unit_conflict_copy_close jj.
Qed.


Lemma proof_of_solver_propagate_entail_wit_15_2_unit_conflict_copy : solver_propagate_entail_wit_15_2_unit_conflict_copy.
Proof.
  LLM_pre_process ltac:(lia).
  msat_propagate_unit_conflict_copy_close jj.
Qed.



(* Already provided by the generated auto proof.
Lemma proof_of_solver_propagate_entail_wit_18_2_unit_move : solver_propagate_entail_wit_18_2_unit_move.
Proof.
Abort.
*)


Lemma proof_of_solver_propagate_entail_wit_20_11_real_satisfied : solver_propagate_entail_wit_20_11_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_27_2 : solver_propagate_entail_wit_27_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists Mscan watch_memory logical_words scan_wm retained moved rest garbage
    ii jj prop_count simp_count rsn_scan trl_scan Mentry source_words.
  msat_manual_entailer_with lia.
Qed.



Lemma proof_of_solver_propagate_entail_wit_27_4_binary_conflict : solver_propagate_entail_wit_27_4_binary_conflict.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( lvl_next = levels_entry ) as H_lvl_next.
  Right.
  Exists Mnext memory_next logical_next next_wm retained_next moved_next
    rest_next garbage_next ii_next jj_next prop_count_next simp_count_next
    rsn_next trl_next Mentry_next source_words_next.
  msat_propagate_binary_keep_close H_lvl_next.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_14_pure : solver_propagate_partial_solve_wit_14_pure.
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


Lemma proof_of_solver_propagate_partial_solve_wit_247_scan_same_pure : solver_propagate_partial_solve_wit_247_scan_same_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  msat_propagate_close_scan_first_lit_assigned.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_253_scan_move_pure : solver_propagate_partial_solve_wit_253_scan_move_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  msat_propagate_close_scan_first_lit_assigned.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_302_scan_same_pure : solver_propagate_partial_solve_wit_302_scan_same_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_27 : solver_propagate_which_implies_wit_27.
Proof.
LLM_pre_process ltac:(lia || int_auto).
bind_fact ( solver_propagation_scan_semantics n F A_arr K Mscan p 0 retained rest ) as
      H_solver_propagation_scan_semantics.
  bind_fact (minisat_propagation_reuse_scan M0 Mscan p 0 rest) as Hreuse_entry.
  bind_fact ( rest = scan_current :: raw_suffix ) as H_rest.
  bind_fact ( propagation_watch_scan_physical source_words retained moved rest garbage watch_memory ii jj ) as
      H_propagation_watch_scan_physical.
  bind_fact ( clause_lits_pointer scan_current lits ) as H_clause_lits_pointer.
  bind_fact ( 3 <= Zlength clause_contents ) as H_Zlength.
  bind_fact ( real_watch_pair p clause_contents ) as H_real_watch_pair.
  bind_fact ( false_lit = lit_neg_c p ) as H_false_lit.
  bind_fact ( watch0 + false_lit = Znth 0 clause_contents 0 + Znth 1 clause_contents 0 ) as H_watch0_2.
  bind_fact ( sig = 1 - 2 * lit_sign_c watch0 ) as H_sig.
  bind_fact ( Znth (lit_var_c watch0) (mt_assigns (ms_core Mscan)) 0 = sig ) as H_Znth.
  destruct H_solver_propagation_scan_semantics as [Hlive | Hdead].
  2: { destruct Hdead as [Hnz _]; lia. }
  destruct Hlive as [_ [Hweak [Hprop [Hheapready [Hheapcovers
    [Hreasonless [Hlevel [Hp [Hprocessed [Hfrontier Hscan]]]]]]]]]].
  rewrite H_rest in Hscan, Hreuse_entry.
  assert (Htrail_wf : mtrail_wf n (ms_core Mscan)).
  { destruct (solver_propagation_weak_core_facts__propagate n F A_arr K Mscan Hweak)
      as (_ & _ & _ & _ & Htrail). exact Htrail. }
  pose proof (level_of_msolver_view_levels__analyze n Mscan (lit_var_c p)
    (Zlength (mt_lim (ms_core Mscan))) Htrail_wf Hlevel) as Hfocus_cell.
  assert (Hother_true : lit_true (mt_assigns (ms_core Mscan)) watch0).
  { unfold lit_true. rewrite H_Znth, H_sig.
    unfold lit_sig, lit_sign_c. destruct (Z.odd watch0); reflexivity. }
  assert (Hdbwf : db_wf n (msolver_db Mscan)).
  {
    destruct (solver_propagation_weak_core_facts__propagate
      n F A_arr K Mscan Hweak) as [_ [_ [Hdb _]]].
    exact Hdb.
  }
  destruct (msat_propagate_scan_keep_step source_words retained moved rest
    garbage watch_memory ii jj scan_current raw_suffix
    H_propagation_watch_scan_physical H_rest) as [garbage_route Hkeep].
  unfold clause_db_pair_frame. Intros is_learnt.
  unfold clause_db_pair_remainder. Split.
  - Intros co pre post.
    destruct H as [Hprob [Hlits Hlearnt]].
    assert (Hin : In (scan_current, co) (msolver_db Mscan)).
    { unfold msolver_db. apply in_or_app. left. rewrite Hprob.
      apply in_or_app. right. simpl. auto. }
    pose proof (db_wf_obj n (msolver_db Mscan) scan_current co Hdbwf Hin)
      as Hobj.
    unfold obj_wf in Hobj. rewrite Hlits in Hobj.
    destruct Hobj as [Hlen _].
    destruct clause_contents as [|a0 tail0]; cbn in Hlen; [lia|].
    destruct tail0 as [|a1 tail]; cbn in Hlen; [lia|].
    assert (Htail : sublist 2 (Zlength (a0 :: a1 :: tail)) (a0 :: a1 :: tail)
      = tail) by (apply msat_sublist_two_tail).
    set (new_lits := propagation_normalized_clause watch0 false_lit
      (a0 :: a1 :: tail)).
    set (co_new := clause_obj_with_lits co new_lits).
    set (prob_route := pre ++ (scan_current, co_new) :: post).
    set (learnt_route := ms_learnt Mscan).
    set (Mroute := msolver_propagation_db_wmap_update Mscan prob_route
      learnt_route (ms_wm Mscan)).
    assert (Hupdate : db_pair_lits_update (ms_prob Mscan) (ms_learnt Mscan)
        scan_current (a0 :: a1 :: tail) new_lits prob_route learnt_route).
    { left. exists co, pre, post. repeat split; try assumption;
        try reflexivity. }
    assert (Hdb : msolver_db Mscan =
        pre ++ (scan_current, co) :: (post ++ ms_learnt Mscan)).
    { unfold msolver_db. rewrite Hprob, <- app_assoc. reflexivity. }
    assert (Hdb2 : prob_route ++ learnt_route =
        pre ++ (scan_current, co_new) :: (post ++ ms_learnt Mscan)).
    { unfold prob_route, learnt_route. rewrite <- app_assoc. reflexivity. }
    destruct (msat_propagate_clause_watch_facts n Mscan p scan_current co
      a0 a1 tail new_lits co_new false_lit watch0 sig Hdbwf Hin Hlits
      H_Zlength H_real_watch_pair H_watch0_2 H_false_lit H_sig H_Znth Hp
      Hprocessed ltac:(reflexivity) ltac:(reflexivity)) as
      [Hperm [Hentryold [Hentrynew [Honewsafe
        [Hentryperm [Hswap Hhead]]]]]].
    pose proof (msat_propagate_route_facts n F A_arr K Mscan Mroute p
      scan_current co co_new a0 a1 tail new_lits prob_route learnt_route
      pre (post ++ ms_learnt Mscan) retained raw_suffix Hdb Hdb2 Hupdate
      ltac:(reflexivity) Hdbwf Hin Hperm Hentryold Hentrynew Honewsafe
      Hentryperm Hswap Hhead Hweak Hprop Hheapready Hheapcovers Hreasonless
      Hlevel Hp Hprocessed Hfrontier Hscan) as Htransition.
    assert (Hcases : (a0 = lit_neg_c p /\ watch0 = a1) \/
      (a1 = lit_neg_c p /\ watch0 = a0)).
    { pose proof H_real_watch_pair as Hpair. pose proof H_watch0_2 as Hsum.
      change (a0 = lit_neg_c p \/ a1 = lit_neg_c p) in Hpair.
      change (watch0 + false_lit = a0 + a1) in Hsum.
      rewrite H_false_lit in Hsum. destruct Hpair; [left|right]; split; lia. }
    assert (Hreal : is_tag scan_current = false).
    { apply even_not_tag. exact (db_wf_even n (msolver_db Mscan) scan_current co Hdbwf Hin). }
    assert (Hdbnew : db_wf n (prob_route ++ learnt_route)).
    { pose proof (proj2 Htransition) as Hsem_new.
      destruct Hsem_new as [Hlive_new|[Hnonzero _]]; [|contradiction].
      destruct Hlive_new as (_ & Hweak_new & _).
      destruct (solver_propagation_weak_core_facts__propagate n F A_arr K Mroute Hweak_new)
        as (_ & _ & Hdb_new & _). exact Hdb_new. }
    assert (Hreuse_next : minisat_propagation_reuse_scan M0 Mroute p 0 raw_suffix).
    { unfold Mroute.
      eapply minisat_propagation_reuse_real_satisfied__api_reentry;
        [exact Hdbnew|exact Htrail_wf| |exact Hcases|exact Hreal|
         exact Hfocus_cell|exact Hother_true|exact Hreuse_entry].
      unfold new_lits in Hupdate. rewrite H_false_lit in Hupdate. exact Hupdate. }
    Exists watch0 prob_route learnt_route Mroute (retained ++ scan_current :: nil) raw_suffix garbage_route (replace_Znth jj scan_current watch_memory).
    split_pure_spatial.
    + unfold prob_route.
      msat_propagate_db_entry_spatial pre post scan_current co_new
        new_lits Htail Hlearnt H_clause_lits_pointer lits tail.
    + split_pures; apply derivable1s_coq_prop_r;
        try exact Hupdate; try exact Htransition; try exact Hkeep; try exact Hreuse_next;
        try reflexivity.
  - Intros co pre post.
    destruct H as [Hlearntsplit [Hlits Hcolearnt]].
    assert (Hin : In (scan_current, co) (msolver_db Mscan)).
    { unfold msolver_db. apply in_or_app. right. rewrite Hlearntsplit.
      apply in_or_app. right. simpl. auto. }
    pose proof (db_wf_obj n (msolver_db Mscan) scan_current co Hdbwf Hin)
      as Hobj.
    unfold obj_wf in Hobj. rewrite Hlits in Hobj.
    destruct Hobj as [Hlen _].
    destruct clause_contents as [|a0 tail0]; cbn in Hlen; [lia|].
    destruct tail0 as [|a1 tail]; cbn in Hlen; [lia|].
    assert (Htail : sublist 2 (Zlength (a0 :: a1 :: tail)) (a0 :: a1 :: tail)
      = tail) by (apply msat_sublist_two_tail).
    set (new_lits := propagation_normalized_clause watch0 false_lit
      (a0 :: a1 :: tail)).
    set (co_new := clause_obj_with_lits co new_lits).
    set (prob_route := ms_prob Mscan).
    set (learnt_route := pre ++ (scan_current, co_new) :: post).
    set (Mroute := msolver_propagation_db_wmap_update Mscan prob_route
      learnt_route (ms_wm Mscan)).
    assert (Hupdate : db_pair_lits_update (ms_prob Mscan) (ms_learnt Mscan)
        scan_current (a0 :: a1 :: tail) new_lits prob_route learnt_route).
    { right. exists co, pre, post. repeat split; try assumption;
        try reflexivity. }
    assert (Hdb : msolver_db Mscan =
        (ms_prob Mscan ++ pre) ++ (scan_current, co) :: post).
    { unfold msolver_db. rewrite Hlearntsplit, app_assoc. reflexivity. }
    assert (Hdb2 : prob_route ++ learnt_route =
        (ms_prob Mscan ++ pre) ++ (scan_current, co_new) :: post).
    { unfold prob_route, learnt_route. rewrite app_assoc. reflexivity. }
    destruct (msat_propagate_clause_watch_facts n Mscan p scan_current co
      a0 a1 tail new_lits co_new false_lit watch0 sig Hdbwf Hin Hlits
      H_Zlength H_real_watch_pair H_watch0_2 H_false_lit H_sig H_Znth Hp
      Hprocessed ltac:(reflexivity) ltac:(reflexivity)) as
      [Hperm [Hentryold [Hentrynew [Honewsafe
        [Hentryperm [Hswap Hhead]]]]]].
    pose proof (msat_propagate_route_facts n F A_arr K Mscan Mroute p
      scan_current co co_new a0 a1 tail new_lits prob_route learnt_route
      (ms_prob Mscan ++ pre) post retained raw_suffix Hdb Hdb2 Hupdate
      ltac:(reflexivity) Hdbwf Hin Hperm Hentryold Hentrynew Honewsafe
      Hentryperm Hswap Hhead Hweak Hprop Hheapready Hheapcovers Hreasonless
      Hlevel Hp Hprocessed Hfrontier Hscan) as Htransition.
    assert (Hcases : (a0 = lit_neg_c p /\ watch0 = a1) \/
      (a1 = lit_neg_c p /\ watch0 = a0)).
    { pose proof H_real_watch_pair as Hpair. pose proof H_watch0_2 as Hsum.
      change (a0 = lit_neg_c p \/ a1 = lit_neg_c p) in Hpair.
      change (watch0 + false_lit = a0 + a1) in Hsum.
      rewrite H_false_lit in Hsum. destruct Hpair; [left|right]; split; lia. }
    assert (Hreal : is_tag scan_current = false).
    { apply even_not_tag. exact (db_wf_even n (msolver_db Mscan) scan_current co Hdbwf Hin). }
    assert (Hdbnew : db_wf n (prob_route ++ learnt_route)).
    { pose proof (proj2 Htransition) as Hsem_new.
      destruct Hsem_new as [Hlive_new|[Hnonzero _]]; [|contradiction].
      destruct Hlive_new as (_ & Hweak_new & _).
      destruct (solver_propagation_weak_core_facts__propagate n F A_arr K Mroute Hweak_new)
        as (_ & _ & Hdb_new & _). exact Hdb_new. }
    assert (Hreuse_next : minisat_propagation_reuse_scan M0 Mroute p 0 raw_suffix).
    { unfold Mroute.
      eapply minisat_propagation_reuse_real_satisfied__api_reentry;
        [exact Hdbnew|exact Htrail_wf| |exact Hcases|exact Hreal|
         exact Hfocus_cell|exact Hother_true|exact Hreuse_entry].
      unfold new_lits in Hupdate. rewrite H_false_lit in Hupdate. exact Hupdate. }
    Exists watch0 prob_route learnt_route Mroute (retained ++ scan_current :: nil)
      raw_suffix garbage_route (replace_Znth jj scan_current watch_memory).
    split_pure_spatial.
    + unfold learnt_route.
      msat_propagate_db_entry_spatial pre post scan_current co_new
        new_lits Htail Hcolearnt H_clause_lits_pointer lits tail.
    + split_pures; apply derivable1s_coq_prop_r;
        try exact Hupdate; try exact Htransition; try exact Hkeep; try exact Hreuse_next;
        try reflexivity.
Qed.


