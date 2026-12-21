From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_support_c_program.
From SimpleC.Verification Require Import VCPrelude.
Require Import Coq.Reals.Reals.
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
Local Ltac msat_order_select_sift_close_current
    s_pre order_ptr order_cap orderpos_ptr activity_ptr :=
  lazymatch goal with
  | Hsi : order_select_sift_inv ?n ?next ?x ?i ?heap0 ?sift_heap_before
            ?sift_heap_now ?sift_orderpos_now ?assigns0 ?trail0 ?qhead,
    Hseed : fp64_eq ?sift_seed_value_now (Z_to_fp64 ?sift_seed_shadow_now),
    Hact : Zlength ?activity0 = ?n,
    Hz : Znth (?next - 0) ?assigns0 0 = 0,
    Ha : 0 <= Znth (?child - 0) ?sift_heap_now 0,
    Hb : Znth (?child - 0) ?sift_heap_now 0 < ?n,
    Hc : 0 <= Znth (?child + 1 - 0) ?sift_heap_now 0,
    Hd : Znth (?child + 1 - 0) ?sift_heap_now 0 < ?n,
    He : Znth (?child - 0) ?sift_heap_now 0
           <> Znth (?child + 1 - 0) ?sift_heap_now 0 |- _ =>
      replace (next - 0) with next in * by lia;
      replace (child - 0) with child in * by lia;
      replace (child + 1 - 0) with (child + 1) in * by lia;
      replace (Znth child sift_heap_now 0 - 0)
        with (Znth child sift_heap_now 0) in * by lia;
      replace (Znth (child + 1) sift_heap_now 0 - 0)
        with (Znth (child + 1) sift_heap_now 0) in * by lia;
      assert (Hati : Znth i (replace_Znth i x sift_heap_now) 0 = x)
        by (rewrite Znth_replace_Znth_Same; lia);
      rewrite Hati in *;
      pose proof (order_select_sift_close_post__order_select
        n next x i heap0 sift_heap_before sift_heap_now sift_orderpos_now
        assigns0 trail0 qhead Hsi Hz) as Hpost;
      assert (Hcap_range : INT_MIN <= order_cap <= INT_MAX) by lia;
      prop_apply_p (IntArray.undef_seg_valid
        order_ptr (Zlength sift_heap_now) order_cap);
      Intros_p Hcap_room;
      sep_apply_l_atomic (IntArray.full_to_seg orderpos_ptr n
        (replace_Znth x i sift_orderpos_now));
      sep_apply_l_atomic (IntArray.full_to_seg order_ptr
        (Zlength sift_heap_now) (replace_Znth i x sift_heap_now));
      sep_apply_l_atomic (double_array_missing2_refold
        activity_ptr (Znth child sift_heap_now 0)
        (Znth (child + 1) sift_heap_now 0) n activity0
        (conj Ha Hb) (conj Hc Hd) He);
      Exists (replace_Znth i x sift_heap_now) (replace_Znth x i sift_orderpos_now)
        sift_seed_value_now sift_seed_shadow_now;
      rewrite <- (Zlength_replace_Znth sift_heap_now i x);
      sep_apply (Veci.rep_intro &(s_pre # struct "solver_t" ->ₛ "order") order_ptr (replace_Znth i x sift_heap_now) order_cap _ _ _ eq_refl eq_refl eq_refl ltac:(rewrite Zlength_replace_Znth; lia) ltac:(lia) ltac:(vec_buf_solve));
      ((Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]))
  end.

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

Lemma proof_of_solver_reducedb_entail_wit_1 : solver_reducedb_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_open_state.
  try subst retval_3. try subst retval_2. try subst retval_2.
  assert (Hlen : Zlength (db_words (ms_learnt M0)) = Zlength words_sorted) by lia.
  rewrite ?Hlen.
  sep_apply (Vecp.rep_ptr_intro &(s # struct "solver_t" ->ₛ "learnts") p words_sorted cap _ _ _ eq_refl eq_refl eq_refl);
    [ | first [lia | vec_buf_solve] .. ].
  subst Msorted.
  Exists (msolver_reorder_learnts M0 db_sorted) words_sorted.
  unfold msolver_reorder_learnts in *; simpl in *.
  split_pure_spatial.
  - change (solver_db_mutation_frame_at s _ levels_ptr)
      with (solver_db_mutation_frame_at s M0 levels_ptr).
    cancel (solver_db_mutation_frame_at s M0 levels_ptr).
    cancel.
  - split_pures.
    + dump_pre_spatial. tauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.



Lemma proof_of_solver_reducedb_entail_wit_5_3 : solver_reducedb_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (nw := replace_Znth j (Znth (i - 0) words 0) words).
  assert (Hnl : Zlength nw = Zlength words).
  { subst nw.
    rewrite Zlength_replace_Znth.
    lia. }
  sep_apply_l_atomic (PtrArray.full_to_seg learnts (Zlength words) nw).
  rewrite <- Hnl.
  sep_apply (Vecp.rep_ptr_intro &(s # struct "solver_t" ->ₛ "learnts") learnts nw cap
    _ _ _ eq_refl eq_refl eq_refl
    ltac:(pose proof (Zlength_nonneg nw); lia) ltac:(lia) ltac:(vec_buf_solve)).
  subst nw.
  msat_reducedb_open_state.
  Exists Mcur (replace_Znth j (Znth (i - 0) words 0) words).
  split_pure_spatial.
  - cancel (clause_db_rep (ms_learnt Mcur)).
    cancel.
  - split_pures; dump_pre_spatial.
    + unfold db_compaction_step.
      repeat split; auto.
    + repeat match goal with |- _ /\ _ => split end.
      all: solve [auto | lia].
Qed.



Lemma proof_of_solver_reducedb_safety_wit_1 : solver_reducedb_safety_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


(* Already provided by the generated auto proof.
Lemma proof_of_solver_reducedb_safety_wit_8 : solver_reducedb_safety_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_open_state.
  bind_fact ( db_compaction_inv Mnext words_next (i + 1) j ) as H_db_compaction_inv.
  sep_apply Vecp.rep_ptr_bounds. Intros_p Hvec.
  unfold db_compaction_inv in H_db_compaction_inv.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.
*)



Lemma proof_of_solver_reducedb_which_implies_wit_8 : solver_reducedb_which_implies_wit_8.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( msolver_inv n F A_arr A_inst Mcur ) as H_msolver_inv.
  bind_fact (msat_fp32_nonnegative activity_now) as H_msat_fp32_nonnegative.
  bind_fact (db_compaction_inv Mcur words i j) as H_db_compaction_inv.
  unfold clause_db_pair_remainder.
  Split.
  - Intros co pre post.
    match goal with
    | Hdb : db_nil = _ ++ _ :: _ /\ _ |- _ => destruct Hdb as [Hbad _]
    end.
    unfold db_nil in Hbad.
    destruct pre; discriminate.
  - Intros co pre post.
    match goal with
    | Hdb : ms_learnt Mcur = _ ++ _ :: _ /\ _ |- _ =>
        destruct Hdb as [Hlearn [Hlits Hlearnt]]
    end.
    assert (Hcin : In (Znth (i - 0) words 0, co) (msolver_db Mcur)).
    { unfold msolver_db.
      rewrite Hlearn.
      apply in_or_app.
      right.
      apply in_or_app.
      right.
      left.
      reflexivity. }
    unfold db_nil.
    rewrite clause_db_rep_nil.
    sep_apply (msat_clause_fields_to_rep n (msolver_db Mcur)
      (Znth (i - 0) words 0) co lits_now activity_now
      (msi_db_wf H_msolver_inv) Hcin Hlits Hlearnt H_msat_fp32_nonnegative).
    rewrite Hlearn.
    split_pure_spatial.
    + sep_apply_r_atomic (clause_db_rep_app_intro pre ((Znth (i - 0) words 0, co) :: post)).
      rewrite clause_db_rep_cons.
      cbn [fst snd].
      cancel (MiniSatClause.rep (Znth (i - 0) words 0) (co_learnt co) (co_lits co)).
      cancel.
    + split_pures.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial.
        unfold db_compaction_inv in H_db_compaction_inv |- *.
        destruct H_db_compaction_inv as [Hj0 [Hji [Hil Hmap]]].
        rewrite Zlength_replace_Znth.
        replace (i - 0) with i by lia.
        split; [lia |]. split; [lia |]. split; [lia |].
        rewrite Hmap. apply msat_db_compaction_shift; lia.
      * dump_pre_spatial. rewrite Zlength_replace_Znth. assumption.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
Qed.



Lemma proof_of_act_clause_rescale_partial_solve_wit_5_pure : act_clause_rescale_partial_solve_wit_5_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_entailer_with ltac:(apply Zlength_nonneg).
Qed.


Lemma proof_of_act_var_bump_partial_solve_wit_6_pure : act_var_bump_partial_solve_wit_6_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Znth (v - 0) orderpos0 0 <> -1 ) as H_Znth.
  bind_fact ( order_heap_wf n heap0 orderpos0 ) as H_order_heap_wf.
  bind_fact ( Zlength activity1 = n ) as H_Zlength.
  unfold order_heap_wf in H_order_heap_wf.
  pose proof
    (heap_wf_orderpos_length n
       {| mh_heap := heap0; mh_orderpos := orderpos0 |} H_order_heap_wf) as Hoplen.
  cbn [mh_orderpos] in Hoplen.
  replace (v - 0) with v in H_Znth by lia.
  assert (Hne : Znth v orderpos0 (-1) <> -1).
  { assert (Hvpos : 0 <= v < Zlength orderpos0) by lia.
    rewrite (Znth_indep orderpos0 v (-1) 0 Hvpos).
    exact H_Znth. }
  assert (Hpre : order_update_pre n v heap0 orderpos0).
  { unfold order_update_pre, order_heap_wf.
    split; [exact H_order_heap_wf |].
    split; [lia | exact Hne]. }
  assert (Hpre_len : order_update_pre (Zlength activity1) v heap0 orderpos0).
  { rewrite H_Zlength. exact Hpre. }
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_learnt_which_implies_wit_1 : clause_learnt_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_clause_new_which_implies_wit_3 : clause_new_which_implies_wit_3.
Proof.
LLM_pre_process ltac:(lia).
  rewrite ?Z.sub_0_r in *.

  copy_fact ( Forall (lit_wf_c cn_n) cn_words ) as H_Forall.
  copy_fact ( solver_support_inv cn_n cn_F cn_A_arr cn_A_inst cn_root cn_M ) as H_msolver_inv.
  pose proof (msi_shape H_msolver_inv) as Hshape.
  pose proof (msi_size H_msolver_inv) as Hsize.
  change (cn_n = ms_size cn_M) in Hsize.
  pose proof (solver_shape_wm_len _ Hshape) as Hwm_len.
  change (Zlength (ms_wm cn_M) =
    2 * ms_size cn_M) in Hwm_len.
  pose proof (Forall_Znth_elim Z (lit_wf_c cn_n)
    cn_words 0 0 H_Forall ltac:(lia)) as Hlit0.
  pose proof (Forall_Znth_elim Z (lit_wf_c cn_n)
    cn_words 0 1 H_Forall ltac:(lia)) as Hlit1.
  pose proof (lit_neg_c_wf _ _ Hlit0) as Hneg0.
  pose proof (lit_neg_c_wf _ _ Hlit1) as Hneg1.
  assert (Hidx0 :
    0 <= lit_neg_c (Znth 0 cn_words 0) <
      Zlength (ms_wm cn_M)) by
    (unfold lit_wf_c in Hneg0; lia).
  assert (Hidx1 :
    0 <= lit_neg_c (Znth 1 cn_words 0) <
      Zlength (ms_wm cn_M)) by
    (unfold lit_wf_c in Hneg1; lia).
  assert (Hne :
    lit_neg_c (Znth 0 cn_words 0) <>
    lit_neg_c (Znth 1 cn_words 0)).
  { apply first_two_neg_distinct_ge2__clause_new; assumption. }
  unfold wlists_rep at 1. Intros_p Hwlshape.
  assert (Hidx0' :
    0 <= lit_neg_c (Znth 0 cn_words 0) < 2 * cn_n)
    by lia.
  assert (Hidx1' :
    0 <= lit_neg_c (Znth 1 cn_words 0) < 2 * cn_n)
    by lia.
  sep_apply (VecpArray.full_split_to_missing2
    cn_wl (lit_neg_c (Znth 0 cn_words 0))
    (lit_neg_c (Znth 1 cn_words 0))
    (2 * cn_n) (ms_wm cn_M) nil Hidx0' Hidx1' Hne).
  unfold VecpArray.vec_store.
  Exists (Znth (lit_neg_c (Znth 0 cn_words 0))
      (ms_wm cn_M) nil) (Znth (lit_neg_c (Znth 1 cn_words 0))
      (ms_wm cn_M) nil).
  unfold clause_new_transaction_rest_at_gen, clause_new_frame_at_gen.
  Intros act asg opos rsn trl tgs.
  Exists act asg opos rsn trl tgs.
  replace (2 * ms_size cn_M) with (2 * cn_n) by lia.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_new_which_implies_wit_5 : clause_new_which_implies_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MiniSatClause.undef, activity_undef, clause_hdr_addr, clause_act_addr, clause_lits_addr.
  Intros_p Hpre.
  destruct Hpre as [Hsize [Hpos Hmod]].
  split_pure_spatial.
  - cancel (IntArray.undef_seg &( c # struct "clause_t" ->ₛ "lits") 0 size).
    cancel.
  - split_pures; dump_pre_spatial.
    + lia.
    + rewrite Z.rem_mod_nonneg by lia. exact Hmod.
Qed.



Lemma proof_of_clause_simplify_entail_wit_1_split_goal_1 : clause_simplify_entail_wit_1_split_goal_1.
Abort.


Lemma proof_of_clause_simplify_entail_wit_1_split_goal_2 : clause_simplify_entail_wit_1_split_goal_2.
Abort.


Lemma proof_of_clause_simplify_entail_wit_1 : clause_simplify_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Zlength_nonneg clause_words) as Hlen.
  unfold clause_simplify_scan_inv.
  rewrite PreH8.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH4.
  split_pure_spatial.
  - sepcon_right_assoc; repeat cancel.
  - split_pures; dump_pre_spatial; repeat split; try assumption; intros; lia.
Qed.


Lemma proof_of_clause_simplify_entail_wit_3_2 : clause_simplify_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | |- _ |-- “ _ ” && _ =>
      apply _derivable1_andp_intros; [ try (dump_pre_spatial; assumption) | ]
  end.
  2: msat_cancel_sound.
  all: msat_clause_simplify_scan_step n i clause_words assigns0 is_learnt retval retval_2
    retval_3 current_lit current_value lits assigns_ptr (1 + (1 - 1)) (retval_2 = 0).
Qed.


Lemma proof_of_clause_simplify_partial_solve_wit_4_pure : clause_simplify_partial_solve_wit_4_pure.
Proof.
  (LLM_pre_process ltac:(lia || int_auto));
    dump_pre_spatial;
    apply clause_hdr_word_nonneg;
    apply Zlength_nonneg.
Qed.


Lemma proof_of_order_select_entail_wit_12_2 : order_select_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left. Left. Right. cbn [poly_store poly_undef_store].
  msat_order_select_sift_capacity s heap cap.
Qed.



Lemma proof_of_order_select_return_wit_3 : order_select_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_order_select_sift_close_current s heap cap orderpos_ptr activity_ptr.
Qed.



(* Already provided by the generated auto proof.
Lemma proof_of_order_select_safety_wit_33 : order_select_safety_wit_33.
Proof.
  msat_order_select_sift_child_bound size.
Qed.
*)


Lemma proof_of_order_select_which_implies_wit_1 : order_select_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( order_select_pre n heap0 orderpos0 assigns0 trail0 qhead ) as H_order_select_pre.
  unfold order_select_pre in H_order_select_pre.
  assert (Hn : 0 <= n).
  { destruct H_order_select_pre as (_ & _ & _ & _ & Hlen & _).
    rewrite <- Hlen. apply Zlength_nonneg. }
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_order_unassigned_return_wit_2 : order_unassigned_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_order_unassigned_noop_return.
Qed.


Lemma proof_of_solver_dlevel_return_wit_1_split_goal_1 : solver_dlevel_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( retval = Zlength lim ) as H_retval.
  subst lim. unfold z_nil in H_retval.
  rewrite Zlength_nil in H_retval. lia.
Qed.


Lemma proof_of_solver_dlevel_return_wit_1 : solver_dlevel_return_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_dlevel_return_wit_1_split_goal_1 lim retval PreH1) as Hinstantiated. Goal_apply Hinstantiated.
Qed.



Lemma proof_of_solver_reducedb_partial_solve_wit_30_pure : solver_reducedb_partial_solve_wit_30_pure.
Proof.
  msat_reducedb_hdr_word_range_pure.
Qed.


Lemma proof_of_solver_reducedb_which_implies_wit_3 : solver_reducedb_which_implies_wit_3.
Proof.
  msat_reducedb_focus_head_clause.
Qed.


Lemma proof_of_sort_which_implies_wit_2 : sort_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic
    (learnt_sort_rep_to_clause_db__sortrnd db activities).
  sep_apply store_double_undef_store_double.
  Exists current.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_sortrnd_partial_solve_wit_13_pure : sortrnd_partial_solve_wit_13_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold sortrnd_split in PreH1.
  destruct PreH1 as [_ [_ [_ [_ [Hll [_ [Hdl _]]]]]]].
  split_pures; dump_pre_spatial.
  all: first
    [ assumption
    | lia
    | apply msat_fp64_eq_finite_refl;
      apply MSatFloatFacts.Z_to_fp64_i32_finite; lia ].
Qed.




Lemma proof_of_clause_cmp_partial_solve_wit_4_pure : clause_cmp_partial_solve_wit_4_pure.
Proof.
  msat_clause_cmp_hdr_word_nonneg.
Qed.


Lemma proof_of_clause_is_lit_return_wit_1 : clause_is_lit_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.odd c) eqn:Hodd.
  - Left.
    assert (Hland : Z.land c 1 = 1).
    { rewrite land_1_mod2.
      apply Z.odd_spec in Hodd. destruct Hodd as [k ->].
      apply Zmod2_pack. lia. }
    unfold clause_is_lit_result, is_tag, msat_true, msat_false.
    (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
  - Right.
    assert (Heven : Z.even c = true).
    { rewrite <- Z.negb_odd, Hodd. reflexivity. }
    assert (Hland : Z.land c 1 = 0).
    { rewrite land_1_mod2.
      apply Z.even_spec in Heven. destruct Heven as [k ->].
      replace (2 * k) with (2 * k + 0) by lia.
      apply Zmod2_pack. lia. }
    unfold clause_is_lit_result, is_tag, msat_true, msat_false.
    msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_new_return_wit_2 : clause_new_return_wit_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
assert (Hnd : NoDup (map lit_var_c cn_words)).
 { match goal with H : clause_new_stage_ready_root _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof H as Hstage
    end.
    unfold clause_new_stage_ready_root in Hstage.
    assert (Hcert : clause_install_pending_cert cn_n cn_F
      (msolver_set_root cn_M cn_root)
      cn_words (solver_selected_is_learnt cn_sel)) by tauto.
    pose proof (clause_install_pending_cert_wf _ _ _ _ _ Hcert) as Hwf.
    tauto. }
 pose proof (first_two_neg_distinct_ge2__clause_new cn_words ltac:(lia) Hnd) as Hdistinct.
 repeat match goal with
 | H : ?v = Vecp.slot _ _ |- _ => is_var v; subst v
 | H : ?v = lit_neg_c _ |- _ => is_var v; subst v
 | H : ?v = tag_of_lit _ |- _ => is_var v; subst v
 end.
 rewrite ?Z.sub_0_r in *.
 unfold clause_new_pending_at_root; cbn zeta.
 unfold clause_watch_word.
 assert (Hchoice : (Z.ltb 2 (Zlength cn_words)) = false)
   by (apply Z.ltb_ge; lia).
 rewrite Hchoice.

 split_pure_spatial.
 - cancel (clause_new_transaction_rest_at_gen s cn_wl
     (lit_neg_c (Znth 0 cn_words 0)) (lit_neg_c (Znth 1 cn_words 0))
     cn_M lvl cn_sel).
   cancel (IntArray.seg begin 0 (Zlength cn_words) cn_words).
   cancel (MiniSatClause.rep c (solver_selected_is_learnt cn_sel) cn_words).
   cancel (Vecp.rep (solver_selected_vec s cn_sel)
     (db_words (solver_selected_db cn_sel cn_M))).
   cancel (clause_db_rep (solver_selected_db cn_sel cn_M)).
   cancel (&( s # struct "solver_t" ->ₛ "size") # Int |-> cn_n).
   msat_entailer_with ltac:(lia || tauto).
 - dump_pre_spatial. tauto.
Qed.


Lemma proof_of_clause_remove_partial_solve_wit_27_pure : clause_remove_partial_solve_wit_27_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_clause_remove_partial_solve_wit_26_pure : clause_remove_partial_solve_wit_26_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_clause_remove_partial_solve_wit_29_pure : clause_remove_partial_solve_wit_29_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.



Lemma proof_of_clause_simplify_entail_wit_3_1 : clause_simplify_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH23 as Hinv.
  unfold clause_simplify_scan_inv in Hinv.
  destruct Hinv as (Hi & Halen & Hlits & Hcells & Hprefix).
  assert (Hhdr : 0 <= clause_hdr_word is_learnt (Zlength clause_words)).
  { apply clause_hdr_word_nonneg.
    apply Zlength_nonneg. }
  rewrite zdiv_equiv in PreH18 by lia.
  rewrite clause_hdr_word_div2 in PreH18 by apply Zlength_nonneg.
  subst retval_3 current_value current_lit.
  rewrite replace_Znth_Znth in PreH1 by lia.
  repeat lazymatch goal with |- _ |-- _ && _ => apply _derivable1_andp_intros end.
  6: {
    rewrite replace_Znth_Znth by lia.
    change (CharArray.full assigns_ptr n assigns0) with (CharArray.seg assigns_ptr 0 n assigns0).
    cancel.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_seg lits 0 i (Zlength clause_words)
         (Znth i clause_words 0) clause_words).
    - dump_pre_spatial; lia.
    - rewrite Z.sub_0_r, replace_Znth_Znth by lia.
      cancel. }
  all: dump_pre_spatial.
  all: try assumption.
  unfold clause_simplify_scan_inv.
  repeat split; auto; try lia;
  intros j Hj;
  destruct (Z.lt_ge_cases j i) as [Hji | Hji].
  - apply Hprefix.
    lia.
  - assert (j = i).
    { lia. }
    subst j.
    unfold packed_lit_satisfying_value, lit_sign_c in PreH12, PreH13 |- *.
    destruct (Z.odd (Znth i clause_words 0)); simpl in *; lia.
Qed.


Lemma proof_of_clause_simplify_partial_solve_wit_5_pure : clause_simplify_partial_solve_wit_5_pure.
Proof.  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH7 as Hinv.
  unfold clause_simplify_scan_inv in Hinv.
  destruct Hinv as (Hi & Halen & Hlits & Hcells & Hprefix).
  assert (Hhdr : 0 <= clause_hdr_word is_learnt (Zlength clause_words))
    by (apply clause_hdr_word_nonneg; apply Zlength_nonneg).
  rewrite zdiv_equiv in PreH2 by lia.
  rewrite clause_hdr_word_div2 in PreH2 by apply Zlength_nonneg.
  repeat lazymatch goal with |- _ |-- _ && _ => apply _derivable1_andp_intros end.
  all: dump_pre_spatial.
  all: first [assumption | lia].
Qed.


Lemma proof_of_clause_simplify_partial_solve_wit_6_pure_split_goal_1 : clause_simplify_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_simplify_lit_range_pure.
Qed.


Lemma proof_of_clause_simplify_partial_solve_wit_6_pure : clause_simplify_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_clause_simplify_partial_solve_wit_6_pure_split_goal_1
       n clause_words assigns0 is_learnt assigns_ptr s c current_lit lits i retval
       PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
       PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16).
Qed.


Lemma proof_of_clause_simplify_partial_solve_wit_10_pure : clause_simplify_partial_solve_wit_10_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_simplify_lit_range_pure.
Qed.


Lemma proof_of_lit_neg_return_wit_2_original_split_goal_1 : lit_neg_return_wit_2_original_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_lit_neg_return_wit_2_original : lit_neg_return_wit_2_original.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_lit_neg_return_wit_2_original_split_goal_1 l PreH1 PreH2).
Qed.


Lemma proof_of_order_select_entail_wit_12_4 : order_select_entail_wit_12_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right. cbn [poly_store poly_undef_store].
  msat_order_select_sift_capacity s heap cap.
Qed.



Lemma proof_of_selectionsort_entail_wit_2_split_goal_1 : selectionsort_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold selectionsort_outer_inv, selectionsort_inner_inv in *.
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_selectionsort_entail_wit_2 : selectionsort_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_selectionsort_entail_wit_2_split_goal_1
       db activities origin size current i PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.


Lemma proof_of_selectionsort_return_wit_1_split_goal_1 : selectionsort_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold selectionsort_outer_inv in *.
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_selectionsort_return_wit_1 : selectionsort_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_selectionsort_return_wit_1_split_goal_1
       db activities origin size current i PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.


Lemma proof_of_solver_reducedb_entail_wit_5_1 : solver_reducedb_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_reducedb_open_state.
  LLM_pre_process ltac:(lia || nia || int_auto).
  msat_reducedb_remove_current_model_first
    n F A_arr A_inst Mcur words i j s levels_ptr.
Qed.















Lemma proof_of_solver_reducedb_entail_wit_6 : solver_reducedb_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hbounds : 0 <= j /\ j <= i + 1 /\ i + 1 <= Zlength words_next).
  { unfold solver_reducedb_loop_state, db_compaction_inv in PreH2. tauto. }
  Exists Mnext words_next.
  split_pure_spatial.
  - sepcon_right_assoc; repeat cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_48_pure : solver_reducedb_partial_solve_wit_48_pure.
Proof.
 msat_reducedb_state_pure.
Qed.
Lemma proof_of_solver_reducedb_partial_solve_wit_50_pure : solver_reducedb_partial_solve_wit_50_pure.
Proof.
 msat_reducedb_state_pure.
Qed.
