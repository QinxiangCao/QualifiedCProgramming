From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_support_c_program.
From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Reals.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Local Open Scope sac.

Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_proof_common.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_support_goal.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_proof_automation.
Local Ltac msat_reducedb_remove_current_model_first nn FF AA AI MM ww ii jj ss lp :=
  let Hinv := fresh "Hinv" in
  let Hcomp := fresh "Hcomp" in
  let Hi := fresh "Hi" in
  let wm := fresh "wm" in
  let st := fresh "st" in
  let Hremove0 := fresh "Hremove0" in
  let Hstats := fresh "Hstats" in
  let Hreasons := fresh "Hreasons" in
  let Hunlocked := fresh "Hunlocked" in
  let co := fresh "co" in
  let pre := fresh "pre" in
  let post := fresh "post" in
  let Hbad := fresh "Hbad" in
  let Hlearn := fresh "Hlearn" in
  let Hlits := fresh "Hlits" in
  let Hlearnt := fresh "Hlearnt" in
  let cc := fresh "c" in
  let Hfresh := fresh "Hfresh" in
  let Hremove := fresh "Hremove" in
  let Mnext := fresh "Mnext" in
  let Hentry := fresh "Hentry" in
  let Hbase_next := fresh "Hbase_next" in
  let Hcapacity := fresh "Hcapacity" in
  let Hinvnext := fresh "Hinvnext" in
  let Hstep := fresh "Hstep" in
  let Hcompnext := fresh "Hcompnext" in
  let Hlearnnext := fresh "Hlearnnext" in
  match goal with
  | _ : vec_buf_ok ?cp ?lr |- _ =>
      sep_apply (Vecp.rep_ptr_intro &(ss # struct "solver_t" ->ₛ "learnts") lr ww cp _ _ _ eq_refl eq_refl eq_refl);
      [ | pose proof (Zlength_nonneg ww); first [lia | vec_buf_solve] .. ]
  end;
  bind_fact (msolver_inv nn FF AA AI MM) as Hinv;
  bind_fact (db_compaction_inv MM ww ii jj) as Hcomp;
  bind_fact (ii < Zlength ww) as Hi;
  unfold clause_remove_post at 1;
  Intros wm st;
  match goal with
  | Hpost : clause_remove_result _ _ _ wm /\ _ |- _ =>
      destruct Hpost as [Hremove0 [Hstats [Hreasons Hunlocked]]]
  end;
  unfold clause_db_pair_remainder at 1;
  Split;
  [ Intros co pre post; match goal with
    | Hdb : db_nil = pre ++ (Znth (ii - 0) ww 0, co) :: post /\ _ |- _ =>
        destruct Hdb as [Hbad _]
    end;
    destruct pre; simpl in Hbad; discriminate
  | Intros co pre post; match goal with
    | Hdb : ms_learnt MM = pre ++ (Znth (ii - 0) ww 0, co) :: post /\ _ |- _ =>
        destruct Hdb as [Hlearn [Hlits Hlearnt]]
    end;
    set (cc := Znth (ii - 0) ww 0);
    assert (Hfresh : ~ In cc (map fst pre)) by
      (eapply db_wf_learnt_split_fresh__reducedb;
       [exact (msi_db_wf Hinv) | exact Hlearn]);
    assert (Hremove : clause_remove_result cc (co_lits co) (ms_wm MM) wm) by
      (unfold cc; rewrite Hlits; exact Hremove0);
    set (Mnext := msolver_remove_clause MM true cc wm st);
    match goal with
    | Hbase : minisat_base_watch_completed ?entry ->
        minisat_base_watch_completed MM |- _ =>
      assert (Hbase_next : minisat_base_watch_completed entry ->
          minisat_base_watch_completed Mnext) by
        (intro Hentry; unfold Mnext;
         apply minisat_base_watch_completed_remove_clause__api_reentry;
         exact (Hbase Hentry))
    end;
    assert (Hcapacity : ms_cap Mnext = ms_cap MM) by reflexivity;
    assert (Hinvnext : msolver_inv nn FF AA AI Mnext) by
      (unfold Mnext; eapply msolver_inv_remove_learnt__reducedb; eassumption);
    assert (Hstep : db_compaction_step MM cc Mnext) by
      (unfold Mnext, db_compaction_step; split;
       [right; exists wm, st; reflexivity | split; reflexivity]);
    assert (Hcompnext : db_compaction_inv Mnext ww (ii + 1) jj) by
      (unfold Mnext, cc;
       eapply db_compaction_inv_remove_current__reducedb;
       [exact (msi_weak Hinv) | exact Hcomp | exact Hi |
        replace (ii - 0) with ii by lia; reflexivity]);
    assert (Hlearnnext : ms_learnt Mnext = pre ++ post) by
      (unfold Mnext;
       exact (msolver_remove_learnt_split_proj__reducedb
         MM cc co pre post wm st Hlearn Hfresh));
    Exists Mnext ww;
    cancel;
    rewrite Hlearnnext;
    sep_apply (clause_db_rep_app_intro pre post);
    unfold Mnext, cc;
    rewrite (solver_db_mutation_frame_at_remove_learnt__reducedb
      ss MM lp (Znth (ii - 0) ww 0) wm st);
    unfold msolver_remove_clause, msolver_propagation_overlay, msolver_propagation_update;
    unfold db_nil, solver_wlists_handle;
    cbn -[PtrArray.seg store_float];
    eval_ptr_size;
    msat_manual_entailer_with ltac:(int_auto) ].

Lemma proof_of_solver_read_wlist_which_implies_wit_1 : solver_read_wlist_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_9_pure : solver_reducedb_partial_solve_wit_9_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_open_state.
  bind_fact (i < retval ÷ 2) as H_i.
  bind_fact (retval = Zlength words) as H_length.
  rewrite H_length.
  assert (Hlt : i < retval).
  { apply (Z.lt_le_trans _ (Z.quot retval 2) _).
    - exact H_i.
    - apply Z.quot_le_upper_bound.
      + lia.
      + lia. }
  split_pures; dump_pre_spatial; solve [auto | lia].
Qed.


Lemma proof_of_solver_reducedb_which_implies_wit_4 : solver_reducedb_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_focus_learnt
    n F A_arr A_inst Mcur i words lits_now lits_now activity_now
    Hdbi Hact Hpos Hev Hne.
Qed.


Lemma proof_of_sortrnd_entail_wit_3 : sortrnd_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( sortrnd_partition_inv srt_db srt_activities srt_origin current size pivot i j ) as
    H_sortrnd_partition_inv.
  bind_fact ( Zlength current = size ) as H_Zlength.
  unfold sortrnd_left_scan_inv.
  pose proof
    (sortrnd_left_scan_entry__sortrnd
       _ _ _ _ _ _ _ _ H_sortrnd_partition_inv H_Zlength) as [Hb Hinv].
  replace (i + 1 - 1) with i by lia.
  assert (Hrefl : fp64_eq (Z_to_fp64 seed_shadow_now)
                          (Z_to_fp64 seed_shadow_now)).
  { apply msat_fp64_eq_finite_refl.
    apply MSatFloatFacts.Z_to_fp64_i32_finite; lia. }
  Exists seed_value_now seed_shadow_now.
  cancel.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_sortrnd_partial_solve_wit_5_pure : sortrnd_partial_solve_wit_5_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( sortrnd_left_scan_inv srt_db srt_activities srt_origin current size pivot (i - 1) j ) as
    H_sortrnd_left_scan_inv.
  rewrite ?Z.sub_0_r in *.
  unfold sortrnd_left_scan_inv, sortrnd_partition_inv in H_sortrnd_left_scan_inv.
  destruct H_sortrnd_left_scan_inv as [Hdom [Hctx [Hpiv [Hperm Hrest]]]].
  pose proof
    (learnt_sort_segment_domain_Znth__sortrnd _ _ i
       (learnt_sort_segment_domain_perm__sortrnd
          _ _ _ Hperm Hdom) ltac:(lia)) as Hin.
  msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_act_clause_bump_partial_solve_wit_3_pure : act_clause_bump_partial_solve_wit_3_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_entailer_with ltac:(apply Zlength_nonneg).
Qed.


Lemma proof_of_act_var_bump_return_wit_1_split_goal_1 : act_var_bump_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact
    (order_update_post (Zlength activity1) v heap0 orderpos0 heap1 orderpos1)
    as H_order_update_post.
  bind_fact (Zlength activity1 = n) as H_Zlength.
  rewrite H_Zlength in H_order_update_post.
  unfold order_update_post in H_order_update_post.
  destruct H_order_update_post as (_ & Hwf & Hperm & Hiff).
  pose proof (Hiff u ltac:(rewrite <- H_Zlength; exact H)) as Huiff.
  apply (proj2 Huiff).
  exact H0.
Qed.


Lemma proof_of_act_var_bump_return_wit_1_split_goal_2 : act_var_bump_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact
    (order_update_post (Zlength activity1) v heap0 orderpos0 heap1 orderpos1)
    as H_order_update_post.
  bind_fact (Zlength activity1 = n) as H_Zlength.
  rewrite H_Zlength in H_order_update_post.
  unfold order_update_post in H_order_update_post.
  destruct H_order_update_post as (_ & Hwf & Hperm & Hiff).
  pose proof (Hiff u ltac:(rewrite <- H_Zlength; exact H)) as Huiff.
  apply (proj1 Huiff).
  exact H0.
Qed.


Lemma proof_of_act_var_bump_return_wit_1_split_goal_3 : act_var_bump_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact
    (order_update_post (Zlength activity1) v heap0 orderpos0 heap1 orderpos1)
    as H_order_update_post.
  bind_fact (Zlength activity1 = n) as H_Zlength.
  rewrite H_Zlength in H_order_update_post.
  unfold order_update_post in H_order_update_post.
  destruct H_order_update_post as (_ & Hwf & Hperm & Hiff).
  exact Hperm.
Qed.


Lemma proof_of_act_var_bump_return_wit_1_split_goal_4 : act_var_bump_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact
    (order_update_post (Zlength activity1) v heap0 orderpos0 heap1 orderpos1)
    as H_order_update_post.
  bind_fact (Zlength activity1 = n) as H_Zlength.
  rewrite H_Zlength in H_order_update_post.
  unfold order_update_post in H_order_update_post.
  destruct H_order_update_post as (_ & Hwf & Hperm & Hiff).
  exact Hwf.
Qed.


Lemma proof_of_act_var_bump_return_wit_1 : act_var_bump_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply
      (proof_of_act_var_bump_return_wit_1_split_goal_1
         n heap0 orderpos0 activity1 v heap1 orderpos1
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - Goal_apply
      (proof_of_act_var_bump_return_wit_1_split_goal_2
         n heap0 orderpos0 activity1 v heap1 orderpos1
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - Goal_apply
      (proof_of_act_var_bump_return_wit_1_split_goal_3
         n heap0 orderpos0 activity1 v heap1 orderpos1
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - Goal_apply
      (proof_of_act_var_bump_return_wit_1_split_goal_4
         n heap0 orderpos0 activity1 v heap1 orderpos1
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.


Lemma proof_of_act_var_rescale_entail_wit_1 : act_var_rescale_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec n 0) as [-> | Hnpos].
  - Left. Exists activity0. (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
  - Right. Exists activity0 0.
    sep_apply_l_atomic
      (DoubleArray.seg_split_to_missing_i
         activity_ptr 0 0 n activity0 msat_fp64_zero).
    + dump_pre_spatial. lia.
    + unfold double_Znth.
      msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_cmp_partial_solve_wit_2_pure : clause_cmp_partial_solve_wit_2_pure.
Proof.
  msat_clause_cmp_hdr_word_nonneg.
Qed.


Lemma proof_of_clause_cmp_partial_solve_wit_5_pure : clause_cmp_partial_solve_wit_5_pure.
Proof.
  msat_clause_cmp_hdr_word_nonneg.
Qed.


Lemma proof_of_clause_learnt_return_wit_1 : clause_learnt_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hland : Z.land header_2 1 = Z.rem header_2 2).
  { rewrite land_1_mod2. rewrite Z.rem_mod_nonneg by lia. reflexivity. }
  unfold clause_hdr_addr.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_new_entail_wit_3_1 : clause_new_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ?Z.sub_0_r in *.
  cn_pin_learnt cn_sel.
  bind_fact ( c % 2 = 0 ) as H_c.
  bind_fact ( clause_new_stage_ready_root cn_n cn_F cn_A_arr cn_A_inst cn_M cn_M cn_words 1 cn_root ) as H_clause_new_stage_ready.
  pose proof H_clause_new_stage_ready as Hready.
  unfold clause_new_stage_ready_root in Hready.
  destruct Hready as
    (Hphysical & Hwords & Hwords_bound & Hcaps & Hinv & Hpending & Hseed & Hcert).
  pose proof Hphysical as Hshape.
  destruct Hcert as (_ & Hall & _).
  destruct (msat_first_two_lits_wf _ _ Hall ltac:(lia))
    as (Hlit0 & Hlit1 & Hneg0 & Hneg1).
  unfold solver_shape in Hshape.
  unfold lit_wf_c in Hlit0, Hlit1, Hneg0, Hneg1.
  msat_split_after_llm.
  2-23: dump_pre_spatial; solve [auto | lia].
  cancel.
  assert (Hi : i = size) by lia.
  subst i.
  subst size.
  rewrite (sublist_self cn_words
    (Zlength cn_words)) by reflexivity.
  unfold MiniSatClause.rep, clause_hdr_word, activity_state.
  cbn -[Z.mul].
  Exists (fp32_of_real 0.0%R).
  unfold clause_hdr_addr, clause_act_addr, clause_lits_addr.
  cbn -[Z.mul].
  Intros_p Hfloat.
  split_pure_spatial.
  - cancel.
    rewrite (Z.mul_comm (Zlength cn_words) 2).
    cancel.
  - split_pures.
    + dump_pre_spatial.
      split; [apply Zlength_nonneg |].
      split; [lia |].
      rewrite <- (Z.rem_mod_nonneg c 2) by lia.
      exact H_c.
    + dump_pre_spatial.
      replace (fp32_of_real
        (Rdefinitions.Q2R
          {| QArith_base.Qnum := 0; QArith_base.Qden := 10 |})) with
        (fp32_of_real (Rdefinitions.IZR 0)).
      * exact MSatFloatFacts.fp32_of_real_zero_nonnegative.
      * f_equal. lra.
    + dump_pre_spatial.
      exact Hfloat.
Qed.


Lemma proof_of_lit_neg_return_wit_1_bounded : lit_neg_return_wit_1_bounded.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lit_neg_c_wf lit_bound_n l
    ltac:(unfold lit_wf_c; lia)) as Hneg.
  unfold lit_wf_c in Hneg.
  unfold lit_neg_c in *.
  msat_manual_entailer_with lia.
Qed.


Lemma proof_of_lit_var_return_wit_1_bounded_index : lit_var_return_wit_1_bounded_index.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold lit_var_c in *.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2.
  assert (Hlo : 0 <= l / 2) by (apply Z.div_pos; lia).
  assert (Hhi : l / 2 < lv_bound_n)
    by (apply Z.div_lt_upper_bound; lia).
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_order_select_safety_wit_34 : order_select_safety_wit_34.
Proof.
  msat_order_select_sift_child_bound size.
Qed.


Lemma proof_of_solver_read_wlist_return_wit_1 : solver_read_wlist_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_18_pure : solver_reducedb_partial_solve_wit_18_pure.
Proof.
 msat_reducedb_state_pure.
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_39_pure : solver_reducedb_partial_solve_wit_39_pure.
Proof.
 msat_reducedb_state_pure.
Qed.


Lemma proof_of_sortrnd_entail_wit_7 : sortrnd_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  copy_fact ( sortrnd_right_scan_inv srt_db srt_activities srt_origin current size pivot i (j + 1) ) as
    H_sortrnd_right_scan_inv.
  unfold sortrnd_right_scan_inv in H_sortrnd_right_scan_inv.
  destruct H_sortrnd_right_scan_inv as [Hdom [Hctx [Hpiv [Hperm Hrest]]]].
  pose proof
    (learnt_sort_segment_domain_perm__sortrnd
       _ _ _ Hperm Hdom) as Hdom'.
  assert (Hfp : fp64_eq (Z_to_fp64 seed_shadow_now) (Z_to_fp64 seed_shadow_now)).
  { apply msat_fp64_eq_finite_refl.
    apply MSatFloatFacts.Z_to_fp64_i32_finite; lia. }
  Exists seed_value_now seed_shadow_now.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_act_clause_bump_partial_solve_wit_2_pure : act_clause_bump_partial_solve_wit_2_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_entailer_with ltac:(apply Zlength_nonneg).
Qed.


Lemma proof_of_clause_activity_return_wit_1 : clause_activity_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshift : Z.shiftr (clause_hdr_word msat_true size) 1 = size).
  { unfold clause_hdr_word, msat_true.
    rewrite Z.shiftr_div_pow2 by lia.
    change ((2 * size + 1) / 2 = size).
    replace (2 * size + 1) with (1 + size * 2) by lia.
    rewrite Z.div_add by lia. simpl. lia. }
  rewrite Hshift.
  unfold clause_act_addr, clause_lits_addr, clause_hdr_addr, msat_fp32_same.
  unfold clause_hdr_word, msat_true in *.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_cmp_partial_solve_wit_9_pure : clause_cmp_partial_solve_wit_9_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_entailer_with ltac:(apply Zlength_nonneg).
Qed.


Lemma proof_of_clause_new_entail_wit_1_split_goal_1 : clause_new_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst learnt endvar.
  change (sizeof(INT)) with 4 in *.
  replace ((begin + Zlength cn_words * 4 - begin) ÷ 4)
    with (Zlength cn_words) in * by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ 1) with 2.
  assert (Hland : Z.land (Zlength cn_words * 2) cn_sel = 0).
  { assert (cn_sel = 0 \/ cn_sel = 1) as [-> | ->] by lia.
    - apply Z.land_0_r.
    - rewrite land_1_mod2. apply Z_mod_mult. }
  rewrite <- Z.lxor_lor by exact Hland.
  rewrite <- Z.add_nocarry_lxor by exact Hland.
  lia.
Qed.


Lemma proof_of_clause_new_entail_wit_1_split_goal_2 : clause_new_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_clause_new_entail_wit_1 : clause_new_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply
      (proof_of_clause_new_entail_wit_1_split_goal_1
         cn_n cn_F cn_A_arr cn_A_inst cn_M cn_words cn_sel cn_wl cn_root
         begin endvar learnt watch_words0 watch_words1 retval
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
         PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
         PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
         PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
         PreH41 PreH42 PreH43 PreH44 PreH45 PreH46).
  - Goal_apply
      (proof_of_clause_new_entail_wit_1_split_goal_2
         cn_n cn_F cn_A_arr cn_A_inst cn_M cn_words cn_sel cn_wl cn_root
         begin endvar learnt watch_words0 watch_words1 retval
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
         PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
         PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
         PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
         PreH41 PreH42 PreH43 PreH44 PreH45 PreH46).
Qed.


Lemma proof_of_clause_new_which_implies_wit_6 : clause_new_which_implies_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlearnt : cn_sel = 1) by lia.
  subst cn_sel.
  unfold activity_undef, solver_selected_is_learnt, clause_act_addr, clause_lits_addr.
  cbn [Z.eqb negb].
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_remove_partial_solve_wit_14_pure : clause_remove_partial_solve_wit_14_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_remove_watch_in_pure false.
Qed.


Lemma proof_of_clause_remove_partial_solve_wit_11_pure : clause_remove_partial_solve_wit_11_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_clause_remove_partial_solve_wit_13_pure : clause_remove_partial_solve_wit_13_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_remove_watch_in_pure true.
Qed.





Lemma proof_of_clause_simplify_return_wit_1_split_goal_1 : clause_simplify_return_wit_1_split_goal_1.
Proof.
Abort.


Lemma proof_of_clause_simplify_return_wit_1 : clause_simplify_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  split_pure_spatial.
  - subst lits; cancel.
  - split_pures; dump_pre_spatial.
    bind_fact (retval = clause_hdr_word is_learnt (Zlength clause_words) ÷ 2) as H_retval.
    bind_fact (clause_simplify_scan_inv n clause_words assigns0 i) as Hinv.
    unfold clause_simplify_scan_inv in Hinv.
    destruct Hinv as (Hi & Halen & Hlits & Hcells & Hprefix).
    assert (Hhdr : 0 <= clause_hdr_word is_learnt (Zlength clause_words))
      by (apply clause_hdr_word_nonneg; apply Zlength_nonneg).
    rewrite zdiv_equiv in H_retval by lia.
    rewrite clause_hdr_word_div2 in H_retval by apply Zlength_nonneg.
    unfold clause_simplify_result.
    right; split; [reflexivity |].
    intros j Hj; apply Hprefix; lia.
    + exact PreH5.
    + exact PreH6.
Qed.


Lemma proof_of_clause_size_return_wit_1 : clause_size_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshift : Z.shiftr header_2 1 = header_2 ÷ 2).
  { rewrite Z.quot_div_nonneg by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    reflexivity. }
  unfold clause_hdr_addr.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_order_select_entail_wit_2_3 : order_select_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists heap0 orderpos0 v2 z2.
  sep_apply store_float_undef_store_float.
  unfold order_select_loop_inv.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. split; [assumption | unfold incl; auto].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.



Lemma proof_of_order_select_entail_wit_8 : order_select_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; rewrite ?Z.sub_0_r in *; solve [lia | assumption].
Qed.


Lemma proof_of_order_select_entail_wit_12_1 : order_select_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left. Left. Left. cbn [poly_store poly_undef_store].
  msat_order_select_sift_capacity s heap cap.
Qed.



Lemma proof_of_order_select_return_wit_1 : order_select_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hempty : heap_now = @nil Z).
  { apply Zlength_nil_inv.
    pose proof (Zlength_nonneg heap_now).
    lia. }
  subst heap_now.
  pose proof (order_select_loop_empty_post__order_select
    n heap0 orderpos_now assigns0 trail0 qhead PreH3) as Hpost.
  Exists (@nil Z) orderpos_now seed_value_now seed_shadow_now.
  sep_apply Veci.rep_ptr_rep.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [auto | lia].
Qed.



Lemma proof_of_order_update_entail_wit_2_split_goal_1 : order_update_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  (bind_fact ( order_update_pre n v heap0 orderpos0 ) as H_order_update_pre);
    (bind_fact ( 0 <= Znth (Znth v orderpos0 (-1)) heap0 0 ) as H_Znth);
    (bind_fact ( Znth (Znth v orderpos0 (-1)) heap0 0 < n ) as H_Znth_2);
    (unfold order_update_pre, order_heap_wf, heap_wf in H_order_update_pre);
    (cbn in H_order_update_pre);
    (destruct H_order_update_pre as ((Hlen & _) & _));
    (replace (v - 0) with v by lia);
    (rewrite (Znth_indep orderpos0 v 0 (-1)) by lia);
    (replace (Znth v orderpos0 (-1) - 0)
         with (Znth v orderpos0 (-1)) by lia).
  exact H_Znth_2.
Qed.


Lemma proof_of_order_update_entail_wit_2_split_goal_2 : order_update_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  (bind_fact ( order_update_pre n v heap0 orderpos0 ) as H_order_update_pre);
    (bind_fact ( 0 <= Znth (Znth v orderpos0 (-1)) heap0 0 ) as H_Znth);
    (bind_fact ( Znth (Znth v orderpos0 (-1)) heap0 0 < n ) as H_Znth_2);
    (unfold order_update_pre, order_heap_wf, heap_wf in H_order_update_pre);
    (cbn in H_order_update_pre);
    (destruct H_order_update_pre as ((Hlen & _) & _));
    (replace (v - 0) with v by lia);
    (rewrite (Znth_indep orderpos0 v 0 (-1)) by lia);
    (replace (Znth v orderpos0 (-1) - 0)
         with (Znth v orderpos0 (-1)) by lia).
  exact H_Znth.
Qed.


Lemma proof_of_order_update_entail_wit_2 : order_update_entail_wit_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_order_update_entail_wit_2_split_goal_1 n heap0 orderpos0 v p cap PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_order_update_entail_wit_2_split_goal_2 n heap0 orderpos0 v p cap PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hinstantiated. Goal_apply Hinstantiated.
Qed.



Lemma proof_of_solver_reducedb_entail_wit_2_1 : solver_reducedb_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_open_state.
  LLM_pre_process ltac:(lia || nia || int_auto).
  msat_reducedb_remove_current_model_first
    n F A_arr A_inst Mcur words i j s levels_ptr.
Qed.



Lemma proof_of_solver_reducedb_entail_wit_5_2 : solver_reducedb_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (PtrArray.full_to_seg learnts (Zlength words)
    (replace_Znth j (Znth (i - 0) words 0) words)).
  rewrite <- (Zlength_replace_Znth words j (Znth (i - 0) words 0)).
  sep_apply (Vecp.rep_ptr_intro &(s # struct "solver_t" ->ₛ "learnts") learnts
    (replace_Znth j (Znth (i - 0) words 0) words)
    cap _ _ _ eq_refl eq_refl eq_refl).
  2: { rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve]. }
  msat_reducedb_open_state.
  Exists Mcur (replace_Znth j (Znth (i - 0) words 0) words).
  split_pure_spatial.
  - cancel (clause_db_rep (ms_learnt Mcur)).
    cancel.
  - split_pures; dump_pre_spatial.
    + unfold db_compaction_step.
      repeat split; auto.
    + repeat match goal with |- _ /\ _ => split end.
      all: solve [auto | lia | tauto].
Qed.



Lemma proof_of_solver_reducedb_which_implies_wit_1 : solver_reducedb_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold solver_reducedb_pre_at, solver_rep_levels_wl_at, solver_nonlevel_rep_at, solver_nonlevel_rep_nostats_at, solver_db_mutation_frame_at,
    solver_ptrs_rep,
    solver_var_arrays_rep, solver_levels_slice_at,
    clause_new_scalars_frame, solver_vecs_without_learnts_rep,
    solver_scalars_rep, solver_fp_rep, solver_vecs_rep.
  Intros act asg opos rsn trl tgs.
  Exists rsn.
  destruct H as [Hinv [Hq [Hcap Hseed]]].
  assert (Hsort : learnt_sort_domain (ms_learnt M0) (db_words (ms_learnt M0))).
  { unfold learnt_sort_domain, db_words. split.
    - exact (msw_learnt_db (msi_weak Hinv)).
    - apply Permutation_refl. }
  assert (Hnodup : NoDup (db_words (ms_learnt M0))).
  { unfold db_words.
    pose proof (proj1 (msw_db_wf (msi_weak Hinv))) as Hdb.
    unfold msolver_db in Hdb.
    rewrite map_app in Hdb.
    revert Hdb.
    generalize (map fst (ms_prob M0)) as p.
    induction p as [|a p IHp]; intros Hdb.
    - exact Hdb.
    - inversion Hdb as [|x xs Hx Hrest]. subst.
      apply IHp. exact Hrest. }
  Exists act asg opos trl tgs.
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_solver_reducedb_which_implies_wit_7 : solver_reducedb_which_implies_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_focus_learnt
    n F A_arr A_inst Mcur i words lits_now lits_now activity_now
    Hdbi Hact Hpos Hev Hne.
Qed.


Lemma proof_of_sortrnd_partial_solve_wit_7_pure : sortrnd_partial_solve_wit_7_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( sortrnd_right_scan_inv srt_db srt_activities srt_origin current size pivot i (j + 1) ) as
    H_sortrnd_right_scan_inv.
  rewrite ?Z.sub_0_r in *.
  unfold sortrnd_right_scan_inv in H_sortrnd_right_scan_inv.
  destruct H_sortrnd_right_scan_inv as [Hdom [Hctx [Hpiv [Hperm Hrest]]]].
  pose proof
    (learnt_sort_segment_domain_Znth__sortrnd _ _ j
       (learnt_sort_segment_domain_perm__sortrnd
          _ _ _ Hperm Hdom) ltac:(lia)) as Hin.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_sortrnd_which_implies_wit_2 : sortrnd_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
    sep_apply (proj1 (PtrArray.seg_0_shift array i size right)).
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_sortrnd_which_implies_wit_3 : sortrnd_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_r_atomic (proj2 (PtrArray.seg_0_shift array i size right_after)).
  msat_manual_entailer_with ltac:(lia).
Qed.
