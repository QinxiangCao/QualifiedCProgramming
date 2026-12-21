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
Lemma proof_of_solver_propagate_return_wit_1 : solver_propagate_return_wit_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
rename M1 into Mcur.
bind_fact (solver_shape Mcur) as Hshape.
bind_fact (solver_propagation_loop_inv n F A_arr K M0 Mcur cf) as Hloop.
bind_fact (minisat_propagation_reuse_loop n M0 Mcur cf) as Hreuse.
bind_fact (mt_qhead (ms_core M0) >= ms_qtail M0 -> Mcur = M0 /\ cf = 0) as Hidle.
destruct Hloop as [Hframe [[Hzero Hinv] | [Hnonzero [focus [C [Hready [Hcert Hdenotes]]]]]]].
- contradiction.
- destruct Hreuse as [Hcompleted [Hresident Hconflict_resident]].
  assert (Hpending : mt_qhead (ms_core M0) < ms_qtail M0).
  { destruct (Z_lt_ge_dec (mt_qhead (ms_core M0)) (ms_qtail M0)) as [Hlt|Hge].
    - exact Hlt.
    - destruct (Hidle Hge) as [_ Hzero]. contradiction. }
  assert (Hwatch : minisat_base_watch_completed M0 -> minisat_watch_conflict_ready n Mcur).
  { intro Hentry. exact (proj2 (Hcompleted Hentry) Hnonzero). }
  pose proof (Hconflict_resident Hnonzero) as Hfalse.
  unfold solver_propagate_open_at.
  lazymatch goal with
  | |- _ |-- ?T =>
      assert (Hcut : solver_rep_assigns_levels_at s Mcur assigns_entry levels_entry wlists_entry **
        ((( &( "l_Undef" ) ) # Char |-> 0) ** (( &( "true" ) ) # Int |-> 1)) |-- T)
  end.
  { Exists Mcur focus C. msat_manual_entailer_with ltac:(lia || tauto). }
  sep_apply_r_atomic Hcut.
  sep_apply_r_atomic (solver_propagation_open_refold__propagate s Mcur assigns_entry rsn levels_entry trl wlists_entry Hshape).
  cancel (&( "true") # Int |-> 1).
  cancel.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_30 : solver_propagate_which_implies_wit_30.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (raw_prefix ++ scan_current :: raw_suffix = watch_memory) as H_raw_prefix.
  rewrite <- H_raw_prefix.
  unfold propagation_ptr_segment.
  prop_apply_p (PtrArray.seg_valid begin 0 ii raw_prefix).
  Intros.
  prop_apply_p (PtrArray.seg_valid begin (ii + 1)
    (Zlength source_words) raw_suffix).
  Intros.
  sep_apply (PtrArray.seg_single begin ii scan_current).
  sep_apply (PtrArray.seg_merge_to_seg begin 0 ii (ii + 1)
    raw_prefix (scan_current :: nil) ltac:(lia)).
  sep_apply (PtrArray.seg_merge_to_full begin 0 (ii + 1)
    (Zlength source_words) (raw_prefix ++ scan_current :: nil)
    raw_suffix ltac:(lia)).
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  replace (Zlength source_words - 0) with (Zlength source_words) by lia.
  replace ((raw_prefix ++ scan_current :: nil) ++ raw_suffix) with
    (raw_prefix ++ scan_current :: raw_suffix) by
    (rewrite <- app_assoc; reflexivity).
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_31 : solver_propagate_which_implies_wit_31.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (raw_prefix ++ scan_current :: raw_suffix = watch_memory) as H_raw_prefix.
  bind_fact (Zlength raw_prefix = ii) as H_Zlength.
  pose proof (Znth_split 0 raw_prefix jj ltac:(lia)) as Hsplit.
  rewrite <- H_raw_prefix.
  unfold propagation_ptr_segment.
  prop_apply_p (PtrArray.seg_valid begin (ii + 1)
    (Zlength source_words) raw_suffix).
  Intros.
  sep_apply (PtrArray.seg_single begin jj (Znth jj raw_prefix 0)).
  sep_apply (PtrArray.seg_single begin ii scan_current).
  sep_apply (PtrArray.seg_merge_to_seg begin 0 jj (jj + 1)
    (sublist 0 jj raw_prefix) (Znth jj raw_prefix 0 :: nil) ltac:(lia)).
  sep_apply (PtrArray.seg_merge_to_seg begin 0 (jj + 1) ii
    (sublist 0 jj raw_prefix ++ Znth jj raw_prefix 0 :: nil)
    (sublist (jj + 1) ii raw_prefix) ltac:(lia)).
  sep_apply (PtrArray.seg_merge_to_seg begin 0 ii (ii + 1)
    ((sublist 0 jj raw_prefix ++ Znth jj raw_prefix 0 :: nil) ++
      sublist (jj + 1) ii raw_prefix)
    (scan_current :: nil) ltac:(lia)).
  sep_apply (PtrArray.seg_merge_to_full begin 0 (ii + 1)
    (Zlength source_words)
    (((sublist 0 jj raw_prefix ++ Znth jj raw_prefix 0 :: nil) ++
      sublist (jj + 1) ii raw_prefix) ++ scan_current :: nil)
    raw_suffix ltac:(lia)).
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  replace (Zlength source_words - 0) with (Zlength source_words) by lia.
  rewrite <- !app_assoc.
  simpl.
  cancel.
  rewrite H_Zlength in Hsplit.
  assert (Hwords :
    sublist 0 jj raw_prefix ++
      Znth jj raw_prefix 0 ::
      sublist (jj + 1) ii raw_prefix ++ scan_current :: raw_suffix =
    raw_prefix ++ scan_current :: raw_suffix).
  {
    pose proof
      (f_equal (fun words => words ++ scan_current :: raw_suffix) Hsplit)
      as Happ.
    cbn in Happ.
    rewrite <- app_assoc in Happ.
    symmetry.
    exact Happ.
  }
  rewrite Hwords.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_43 : solver_propagate_which_implies_wit_43.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 Exists (lit_neg_c candidate).
 split_pure_spatial.
 - cancel (Vecp.rep (Vecp.slot wlists_entry (lit_neg_c candidate)) destination_words_now).
 - dump_pre_spatial. constructor; auto.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_46 : solver_propagate_which_implies_wit_46.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold propagation_replacement_scan_inv in PreH1 |- *.
  destruct PreH1 as [Hrange [Hwf [Hslot [Hfalse Hprefix]]]].
  assert (Hnext : 2 <= offset + 1 <= Zlength
    (propagation_normalized_clause watch0 false_lit clause_contents)).
  { rewrite propagation_normalized_clause_length by lia; lia. }
  sep_apply store_char_undef_store_char.
  split_pure_spatial; [cancel | dump_pre_spatial].
  split; [exact Hnext |].
  split; [exact Hwf |].
  split; [exact Hslot |].
  split; [exact Hfalse |].
  intros j Hj.
    destruct (Z.lt_trichotomy j offset) as [Hlt | [Heq | Hgt]].
    + apply Hprefix. lia.
    + subst j. rewrite <- PreH4.
      unfold lit_false. rewrite PreH6, PreH5.
      unfold lit_sig, lit_sign_c.
      destruct (Z.odd candidate); reflexivity.
    + lia.
Qed.
Lemma proof_of_solver_propagate_which_implies_wit_48 : solver_propagate_which_implies_wit_48.
Proof.
LLM_pre_process ltac:(lia || int_auto).
prop_apply_p (PtrArray.full_Zlength begin
    (Zlength source_words) candidate_post_memory).
  Intros_p Hcandidate_len.
  sep_apply (PtrArray.full_to_seg begin
    (Zlength source_words) candidate_post_memory).
  destruct (Z.eq_dec jj ii) as [Heq | Hneq].
  - subst jj. Left. split_pure_spatial.
    2: { split_pures; dump_pre_spatial; lia. }
    unfold propagation_ptr_segment.
    sep_apply (PtrArray.seg_split_to_seg begin 0 ii
      (Zlength source_words) candidate_post_memory ltac:(lia)).
    sep_apply (PtrArray.seg_split_to_seg begin ii (ii + 1)
      (Zlength source_words)
      (sublist (ii - 0) (Zlength source_words - 0)
        candidate_post_memory) ltac:(lia)).
    rewrite !Zsublist_Zsublist by lia.
    replace (ii - 0) with ii by lia.
    replace (ii + 1 - ii) with 1 by lia.
    replace (0 + ii) with ii by lia.
    replace (1 + ii) with (ii + 1) by lia.
    replace (Zlength source_words - ii + ii)
      with (Zlength source_words) by lia.
    rewrite sublist_single with (d := 0)
      by (rewrite Hcandidate_len; lia).
    sep_apply_l_atomic (PtrArray.seg_unfold begin ii (ii + 1) nil
      (Znth ii candidate_post_memory 0)).
    sep_apply_l_atomic (PtrArray.seg_empty begin (ii + 1) (ii + 1)).
    Intros_p Htriv.
    msat_manual_entailer_with ltac:(lia).
  - Right. split_pure_spatial.
    2: { split_pures; dump_pre_spatial; lia. }
    unfold propagation_ptr_segment.
    sep_apply (PtrArray.seg_split_to_seg begin 0 jj
      (Zlength source_words) candidate_post_memory ltac:(lia)).
    sep_apply (PtrArray.seg_split_to_seg begin jj (jj + 1)
      (Zlength source_words)
      (sublist (jj - 0) (Zlength source_words - 0)
        candidate_post_memory) ltac:(lia)).
    rewrite !Zsublist_Zsublist by lia.
    replace (jj - 0) with jj by lia.
    replace (jj + 1 - jj) with 1 by lia.
    replace (0 + jj) with jj by lia.
    replace (1 + jj) with (jj + 1) by lia.
    replace (Zlength source_words - jj + jj)
      with (Zlength source_words) by lia.
    sep_apply (PtrArray.seg_split_to_seg begin (jj + 1) ii
      (Zlength source_words)
      (sublist (jj + 1) (Zlength source_words)
        candidate_post_memory) ltac:(lia)).
    rewrite !Zsublist_Zsublist by lia.
    replace (0 + (jj + 1)) with (jj + 1) by lia.
    replace (ii - (jj + 1) + (jj + 1)) with ii by lia.
    replace (Zlength source_words - (jj + 1) + (jj + 1))
      with (Zlength source_words) by lia.
    sep_apply (PtrArray.seg_split_to_seg begin ii (ii + 1)
      (Zlength source_words)
      (sublist ii (Zlength source_words) candidate_post_memory) ltac:(lia)).
    rewrite !Zsublist_Zsublist by lia.
    replace (ii + 1 - ii) with 1 by lia.
    replace (0 + ii) with ii by lia.
    replace (1 + ii) with (ii + 1) by lia.
    replace (Zlength source_words - ii + ii)
      with (Zlength source_words) by lia.
    rewrite !sublist_single with (d := 0)
      by (rewrite Hcandidate_len; lia).
    sep_apply_l_atomic (PtrArray.seg_unfold begin jj (jj + 1) nil
      (Znth jj candidate_post_memory 0)).
    sep_apply_l_atomic (PtrArray.seg_empty begin (jj + 1) (jj + 1)).
    Intros_p Htriv1.
    sep_apply_l_atomic (PtrArray.seg_unfold begin ii (ii + 1) nil
      (Znth ii candidate_post_memory 0)).
    sep_apply_l_atomic (PtrArray.seg_empty begin (ii + 1) (ii + 1)).
    Intros_p Htriv2.
    change (sizeof (PTR)) with ptr_size_Z.
    msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_49 : solver_propagate_which_implies_wit_49.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH1 as Henq.
  unfold enqueue_input in Henq.
  destruct Henq as (_ & _ & Ha & Hl & Hr & Ht & Hq & _).
  unfold enqueue_state_at, solver_propagation_scan_core_at, stats_propagate_scan.
  Exists rsn trl.
  repeat progress (split_pure_spatial || split_pures).
  - rewrite !msat_dot_field_addr_arrow.
    msat_cancel_sound.
    csimpl.
    cancel.
  - dump_pre_spatial. exact PreH1.
  - dump_pre_spatial. lia.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_55 : solver_propagate_which_implies_wit_55.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_propagate_entail_wit_1 : solver_propagate_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold solver_propagate_open_at, stats_propagations, stats_inspects in *.
  pose proof (minisat_propagation_reuse_loop_initial__api_reentry n M0)
    as Hreuse_initial.
  Exists M0 rsn trl.
  split_pure_spatial.
  - cancel (solver_propagate_frame s M0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption.
    unfold solver_propagation_loop_inv, propagation_caller_frame.
    intuition.
  all: intuition.
Qed.


Lemma proof_of_solver_propagate_entail_wit_11_10_scan_same : solver_propagate_entail_wit_11_10_scan_same.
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
  msat_propagate_scan_step_close 0 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_1_scan_move : solver_propagate_entail_wit_12_1_scan_move.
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



Lemma proof_of_solver_propagate_entail_wit_12_12_scan_move : solver_propagate_entail_wit_12_12_scan_move.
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



Lemma proof_of_solver_propagate_entail_wit_20_10_real_satisfied : solver_propagate_entail_wit_20_10_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_16_real_satisfied : solver_propagate_entail_wit_20_16_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_28_1 : solver_propagate_entail_wit_28_1.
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
          let Hcut := fresh "Hcut" in
          assert (Hcut : R ** (((( &( "l_Undef" ) )) # Char |-> 0) **
            ((( &( "true" ) )) # Int |-> 1)) |-- T);
          [ Split; [Left | Right];
            let a := fresh "trl" in let b := fresh "rsn" in
            let c := fresh "Mfinish" in let d := fresh "lvl" in
            Intros a b c d; unfold propagation_scan_finish_arm_normal; Intros;
            Exists c b d a; msat_manual_entailer_with lia
          | sep_apply_r_atomic Hcut; sep_apply_r_atomic Hfinish;
            msat_manual_entailer_with lia ]
      end
  end.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_245_scan_move_pure : solver_propagate_partial_solve_wit_245_scan_move_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  msat_propagate_close_scan_first_lit_assigned.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_254_scan_move_pure : solver_propagate_partial_solve_wit_254_scan_move_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ?Z.sub_0_r in *.
  split_pures; dump_pre_spatial.
  lia.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_255_scan_move_pure : solver_propagate_partial_solve_wit_255_scan_move_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  bind_fact ( Znth (retval_5 - 0) (mt_assigns (ms_core Mscan)) 0 = 0 + (0 - 1) ) as H_Znth.
  bind_fact ( retval_5 = lit_var_c (Znth 1 clause_contents 0) ) as H_retval_3.
  bind_fact ( retval_4 = lit_sign_c (Znth 1 clause_contents 0) ) as H_retval_2.
  rewrite Z.sub_0_r in H_Znth.
  subst retval_5 retval_4.
  split_pures; dump_pre_spatial; solve [auto | lia].
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_267_scan_same_pure : solver_propagate_partial_solve_wit_267_scan_same_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  msat_propagate_close_scan_first_lit_assigned.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_313_scan_same_pure : solver_propagate_partial_solve_wit_313_scan_same_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_12 : solver_propagate_which_implies_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (solver_shape Mscan) as Hshape.
  subst confl0.
  Exists (ms_binary Mscan).
  sep_apply_l_atomic (solver_binary_open_for_write Mscan Hshape).
  unfold clause_hdr_addr.
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (first [assumption | lia])] ..]).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_35 : solver_propagate_which_implies_wit_35.
Proof.
LLM_pre_process ltac:(lia || int_auto).
bind_fact ( 0 <= lit_var_c candidate ) as H_lit_var_c.
  assert (Hcandidate : 0 <= candidate).
  {
    unfold lit_var_c in H_lit_var_c.
    pose proof (Z.mod_pos_bound candidate 2 ltac:(lia)) as Hmod.
    pose proof (Z.div_mod candidate 2 ltac:(lia)) as Hdivmod.
    lia.
  }
  assert (Hcandidate_wf : lit_wf_c (ms_size Mscan) candidate).
  {
    unfold lit_wf_c.
    pose proof (lit_pack_unpack candidate Hcandidate) as Hpack.
    pose proof (lit_sign_c_range candidate) as Hsign.
    lia.
  }
  pose proof (lit_neg_c_wf (ms_size Mscan) candidate Hcandidate_wf) as Hneg_wf.
  unfold lit_wf_c in Hneg_wf.
  msat_manual_entailer_with ltac:(lia).
Qed.
