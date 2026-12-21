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
    cbn;
    unfold db_nil, solver_wlists_handle, PtrArray.seg;
    eval_ptr_size;
    msat_manual_entailer_with ltac:(int_auto) ].

Lemma proof_of_act_clause_bump_which_implies_wit_1 : act_clause_bump_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( learnt_db db ) as H_learnt_db.
  bind_fact ( In c (db_words db) ) as H_In.
  sep_apply
    (learnt_clause_focus_by_word__act_var_bump db c H_learnt_db H_In).
  Intros clause_words activity_now.
  Exists clause_words activity_now.
  destruct H as (_ & _ & Hnonneg & Hpos & Hmod).
  split_pure_spatial.
  - cancel (clause_db_pair_remainder db_nil db c msat_true clause_words).
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H_learnt_db.
    + dump_pre_spatial. exact H_In.
    + dump_pre_spatial. exact Hnonneg.
    + dump_pre_spatial. exact Hpos.
    + dump_pre_spatial. rewrite Z.rem_mod_nonneg by lia. exact Hmod.
Qed.


Lemma proof_of_act_clause_bump_which_implies_wit_2_split_goal_spatial : act_clause_bump_which_implies_wit_2_split_goal_spatial.
Proof.
  (LLM_pre_process ltac:(lia || int_auto));
  bind_fact ( c % 2 = 0 ) as H_c.
  unfold clause_db_pair_remainder at 1.
  Split.
  + Intros co pre post.
    destruct H as (Hdb & Hlits & Htag).
    unfold db_nil in Hdb. destruct pre; discriminate Hdb.
  + Intros co pre post.
    destruct H as (Hdb & Hlits & Htag).
    subst db. unfold msat_true in *; simpl in Htag.
    assert (Hmod : c mod 2 = 0) by
      (rewrite <- (Z.rem_mod_nonneg c 2) by lia; exact H_c).
    sep_apply_r_atomic (clause_db_rep_app_intro pre ((c, co) :: post)).
    rewrite clause_db_rep_cons.
    unfold MiniSatClause.rep, activity_state.
    cbn [fst snd]. rewrite Htag, Hlits.
    Exists a_v. unfold db_nil. simpl.
    split_pure_spatial.
    * cancel.
      cancel (clause_hdr_addr c # Int |-> clause_hdr_word true (Zlength clause_words)).
      cancel (clause_act_addr c (Zlength clause_words) # Float |-> a_v).
    * split_pures; dump_pre_spatial.
      -- repeat split; [apply Zlength_nonneg | exact PreH4 | exact Hmod].
      -- exact PreH6.
Qed.


Lemma proof_of_act_clause_bump_which_implies_wit_2_split_goal_1 : act_clause_bump_which_implies_wit_2_split_goal_1.
Proof.
  (LLM_pre_process ltac:(lia || int_auto));
  bind_fact ( c % 2 = 0 ) as H_c.
  unfold clause_db_pair_remainder at 1.
  Split.
  + Intros co pre post.
    destruct H as (Hdb & Hlits & Htag).
    unfold db_nil in Hdb. destruct pre; discriminate Hdb.
  + Intros co pre post.
    destruct H as (Hdb & Hlits & Htag).
    subst db. dump_pre_spatial.
    unfold db_words. rewrite map_app. simpl.
    apply in_or_app. right. left. reflexivity.
Qed.


Lemma proof_of_act_clause_bump_which_implies_wit_2 : act_clause_bump_which_implies_wit_2.
Proof.
aggressive_pre_process.
- pose proof (@proof_of_act_clause_bump_which_implies_wit_2_split_goal_spatial db clause_words a_v c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6) as Hinstantiated. Goal_apply Hinstantiated.
- pose proof (@proof_of_act_clause_bump_which_implies_wit_2_split_goal_1 db clause_words a_v c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6) as Hinstantiated. Goal_apply Hinstantiated.
Qed.


Lemma proof_of_act_var_bump_return_wit_2_split_goal_1 : act_var_bump_return_wit_2_split_goal_1.
Proof.
  (LLM_pre_process ltac:(lia || int_auto));
  auto using Permutation_refl.
Qed.


Lemma proof_of_act_var_bump_return_wit_2_split_goal_2 : act_var_bump_return_wit_2_split_goal_2.
Proof.
  (LLM_pre_process ltac:(lia || int_auto));
  auto using Permutation_refl.
Qed.


Lemma proof_of_act_var_bump_return_wit_2_split_goal_3 : act_var_bump_return_wit_2_split_goal_3.
Proof.
  (LLM_pre_process ltac:(lia || int_auto));
  auto using Permutation_refl.
Qed.


Lemma proof_of_act_var_bump_return_wit_2 : act_var_bump_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_act_var_bump_return_wit_2_split_goal_1
      n heap0 orderpos0 activity1 v PreH1 PreH2 PreH3 PreH4 PreH5).
  - Goal_apply (proof_of_act_var_bump_return_wit_2_split_goal_2
      n heap0 orderpos0 activity1 v PreH1 PreH2 PreH3 PreH4 PreH5).
  - Goal_apply (proof_of_act_var_bump_return_wit_2_split_goal_3
      n heap0 orderpos0 activity1 v PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.


Lemma proof_of_clause_cmp_return_wit_2 : clause_cmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (fp32_lt retval_3 retval_4) as H_fp32_lt.
  bind_fact (msat_fp32_same retval_4 y_activity) as H_msat_fp32_same.
  bind_fact (msat_fp32_same retval_3 x_activity) as H_msat_fp32_same_2.
  bind_fact (retval_2 = clause_hdr_word msat_true (Zlength y_words) ÷ 2) as H_retval_2.
  bind_fact (retval > 2) as H_retval.
  bind_fact (retval = clause_hdr_word msat_true (Zlength x_words) ÷ 2) as H_retval_3.
  bind_fact (0 < x) as H_x_pre.
  bind_fact (x % 2 = 0) as H_x_pre_2.
  bind_fact (0 < y) as H_y_pre.
  bind_fact (y % 2 = 0) as H_y_pre_2.
  bind_fact (msat_fp32_nonnegative x_activity) as H_msat_fp32_nonnegative.
  bind_fact (msat_fp32_nonnegative y_activity) as H_msat_fp32_nonnegative_2.
  pose proof (clause_hdr_word_quot2__clause_cmp true (Zlength x_words)
    (Zlength_nonneg x_words)) as Hxlen0.
  unfold msat_true in H_retval_2, H_retval_3.
  apply Z.gt_lt in H_retval.
  assert (Hxlen : 2 < Zlength x_words).
  { rewrite <- Hxlen0, <- H_retval_3.
    exact H_retval. }
  assert (Hxmod : x mod 2 = 0).
  { apply rem_two_mod_two__clause_cmp.
    exact H_x_pre_2. }
  assert (Hymod : y mod 2 = 0).
  { apply rem_two_mod_two__clause_cmp.
    exact H_y_pre_2. }
  unfold msat_fp32_same in H_msat_fp32_same, H_msat_fp32_same_2.
  subst retval_4 retval_3.
  unfold msat_true.
  sep_apply_r_atomic (learnt_cmp_result_lt_two_activity_first__clause_cmp
    db activities x x_words x_activity
    y y_words y_activity
    H_x_pre Hxmod H_msat_fp32_nonnegative H_y_pre Hymod H_msat_fp32_nonnegative_2
    Hxlen (or_intror H_fp32_lt)).
  Intros.
  cancel.
Qed.


Lemma proof_of_clause_new_return_wit_1 : clause_new_return_wit_1.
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
 assert (Hchoice : (Z.ltb 2 (Zlength cn_words)) = true)
   by (apply Z.ltb_lt; lia).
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
   cancel.
 - dump_pre_spatial. tauto.
Qed.



Lemma proof_of_order_select_entail_wit_7 : order_select_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (order_select_loop_inv n heap0 heap_now orderpos_now assigns0 trail0 qhead) as H_order_select_loop_inv.
  pose proof
    (order_select_loop_inv_cell_range__order_select
       n heap0 heap_now orderpos_now assigns0 trail0 qhead
       (retval_2 - 1) H_order_select_loop_inv ltac:(lia)) as Hlast_range.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_order_select_entail_wit_11_1 : order_select_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( order_select_sift_inv n next x i heap0 sift_heap_before sift_heap_now sift_orderpos_now assigns0
      trail0 qhead ) as H_order_select_sift_inv.
  bind_fact ( Zlength sift_heap_now = size ) as H_Zlength.
  bind_fact ( 0 <= Znth (child - 0) sift_heap_now 0 ) as H_Znth.
  bind_fact ( Znth (child - 0) sift_heap_now 0 < n ) as H_Znth_2.
  bind_fact ( 0 <= Znth (child + 1 - 0) sift_heap_now 0 ) as H_Znth_3.
  bind_fact ( Znth (child + 1 - 0) sift_heap_now 0 < n ) as H_Znth_4.
  bind_fact ( Znth (child - 0) sift_heap_now 0 <> Znth (child + 1 - 0) sift_heap_now 0 ) as H_Znth_5.
  msat_order_select_offsets_all child (child + 1) sift_heap_now.
  set (heap' :=
    replace_Znth i (Znth child sift_heap_now 0) sift_heap_now).
  set (orderpos' := replace_Znth (Znth i heap' 0) i sift_orderpos_now).
  assert (Hmoved : Znth i heap' 0 = Znth child sift_heap_now 0).
  { subst heap'. rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hsift :
    order_select_sift_inv n next x child heap0 sift_heap_before
      heap' orderpos' assigns0 trail0 qhead).
  { subst orderpos'. rewrite Hmoved.
    apply order_select_sift_inv_step__order_select.
    - exact H_order_select_sift_inv.
    - lia.
    - lia. }
  assert (Hheaplen : Zlength heap' = Zlength sift_heap_now) by apply Zlength_replace_Znth.
  sep_apply_l_atomic (IntArray.full_to_seg orderpos_ptr n orderpos').
  sep_apply_l_atomic (IntArray.full_to_seg heap
    (Zlength sift_heap_now) heap').
  rewrite <- Hheaplen.
  sep_apply (Veci.rep_ptr_intro &(s # struct "solver_t" ->ₛ "order") heap heap' cap _ _ _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(vec_buf_solve)).
  assert (Hsz2 : size = Zlength sift_heap_now) by lia.
  assert (Hsz : Zlength heap' = size) by lia.
  sep_apply
    (double_array_missing2_refold activity_ptr
      (Znth child sift_heap_now 0)
      (Znth (child + 1) sift_heap_now 0)
      n activity0 (conj H_Znth H_Znth_2) (conj H_Znth_3 H_Znth_4) H_Znth_5).
  msat_sift_next_reads child n size heap' orderpos'
    Hsz Hsz2 Hsift sift_seed_shadow_now sift_seed_value_now
    sift_heap_before activity_ptr activity0.
Qed.



Lemma proof_of_order_select_return_wit_4 : order_select_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_order_select_sift_close_current s heap cap orderpos_ptr activity_ptr.
Qed.



Lemma proof_of_order_select_return_wit_7 : order_select_return_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Znth (retval_2 - 0) assigns0 0 = 0 ) as H_Znth.
  bind_fact ( 0 <= retval_2 ) as H_retval.
  bind_fact ( retval_2 < n ) as H_retval_2.
  bind_fact ( order_select_pre n heap0 orderpos0 assigns0 trail0 qhead ) as H_order_select_pre.
  replace (retval_2 - 0) with retval_2 in * by lia.
  pose proof (order_select_noop_post__order_select
    n retval_2 heap0 orderpos0 assigns0 trail0 qhead
    H_order_select_pre (conj H_retval H_retval_2) H_Znth) as Hpost.
  Exists heap0 orderpos0 v2_2 z2.
  Intros.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    all: solve [auto | lia].
Qed.



Lemma proof_of_order_update_return_wit_2 : order_update_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( order_update_pre n v heap0 orderpos0 ) as H_order_update_pre.
  bind_fact ( order_update_loop_inv n v heap0 x i heap_now orderpos_now ) as H_order_update_loop_inv.
  bind_fact ( 0 <= x ) as H_x.
  bind_fact ( x < n ) as H_x_2.
  bind_fact ( 0 <= Znth (parent - 0) heap_now 0 ) as H_Znth.
  bind_fact ( Znth (parent - 0) heap_now 0 < n ) as H_Znth_2.
  bind_fact ( x <> Znth (parent - 0) heap_now 0 ) as H_x_3.
  replace (x - 0) with x in * by lia.
  replace (parent - 0) with parent in * by lia.
  replace (Znth parent heap_now 0 - 0)
    with (Znth parent heap_now 0) in * by lia.
  pose proof (order_update_close_post__order_update
    n v heap0 orderpos0 x i heap_now orderpos_now H_order_update_pre H_order_update_loop_inv) as Hpost.
  sep_apply_l_atomic (IntArray.full_to_seg orderpos_ptr n
    (replace_Znth x i orderpos_now)).
  sep_apply_l_atomic (IntArray.full_to_seg heap
    (Zlength heap_now) (replace_Znth i x heap_now)).
  sep_apply_l_atomic (double_array_missing2_refold
    activity_ptr x (Znth parent heap_now 0) n activity0
    (conj H_x H_x_2) (conj H_Znth H_Znth_2) H_x_3).
  Exists (replace_Znth i x heap_now) (replace_Znth x i orderpos_now).
  replace (Zlength heap_now) with (Zlength (replace_Znth i x heap_now))
    by apply Zlength_replace_Znth.
  sep_apply (Veci.rep_intro &(s # struct "solver_t" ->ₛ "order") heap (replace_Znth i x heap_now) cap _ _ _ eq_refl eq_refl eq_refl); [| rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve] ..].
  msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_selectionsort_entail_wit_1_split_goal_1 : selectionsort_entail_wit_1_split_goal_1.
Proof.
Abort.


Lemma proof_of_selectionsort_entail_wit_1 : selectionsort_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold selectionsort_outer_inv in *.
  Exists origin.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_selectionsort_entail_wit_4 : selectionsort_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_int_undef_store_int &( "best_i")).
  sep_apply (store_int_undef_store_int &( "j")).
  sep_apply (store_ptr_undef_store_ptr &( "tmp")).
  bind_fact ( selectionsort_inner_inv db activities origin current size i j best_i ) as H_selectionsort_inner_inv.
  unfold selectionsort_inner_inv in H_selectionsort_inner_inv.
  destruct H_selectionsort_inner_inv as
    (Hcontext & Hdomain & Hperm & Hlen & Hi & Hbest & Hj).
  replace (i - 0) with i by lia.
  replace (best_i - 0) with best_i by lia.
  set (swapped :=
    replace_Znth best_i (Znth i current 0)
      (replace_Znth i (Znth best_i current 0) current)).
  assert (Hswap : Permutation current swapped).
  { subst swapped.
    apply selectionsort_swap_perm__solve; lia. }
  assert (Horigin : Permutation origin swapped).
  { eapply Permutation_trans; eauto. }
  assert (Hswapped_len : Zlength swapped = size).
  { subst swapped. rewrite !Zlength_replace_Znth. exact Hlen. }
  Exists swapped.
  unfold selectionsort_outer_inv.
  unfold PtrArray.full, PtrArray.seg, store_array.
  msat_manual_entailer_with ltac:(lia).
Qed.
