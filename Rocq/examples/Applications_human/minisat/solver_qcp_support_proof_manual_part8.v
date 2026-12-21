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

Lemma proof_of_clause_remove_which_implies_wit_2 : clause_remove_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst lits.
  prop_apply_p (IntArray.seg_valid (clause_lits_addr c) 2
    (Zlength clause_words)
    (sublist 2 (Zlength clause_words) clause_words)).
  Intros.
  rewrite Z.mul_0_l, Z.add_0_r, Z.mul_1_l.
  sep_apply (intarray_refold_first_two__clause_remove
    (clause_lits_addr c) clause_words ltac:(lia)).
  sep_apply IntArray.seg_to_undef_seg.
  sep_apply store_int_undef_store_int.
  sep_apply activity_state_undef.
  sep_apply (store_ptr_undef_store_ptr (&("lits"))).
  unfold MiniSatClause.owned.
  cancel (&("lits") # Ptr |->_).
  split_pure_spatial; [cancel; cancel | dump_pre_spatial].
  rewrite Z.rem_mod_nonneg in PreH3 by lia.
  lia.
Qed.




Lemma proof_of_act_clause_decay_return_wit_1_split_goal_1 : act_clause_decay_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply MSatFloatFacts.fp32_nonnegative_mul_positive_finite; assumption.
Qed.


Lemma proof_of_act_clause_decay_return_wit_1 : act_clause_decay_return_wit_1.
Proof.
aggressive_pre_process.
pose proof (@proof_of_act_clause_decay_return_wit_1_split_goal_1 cla_inc0 cla_decay0 PreH1 PreH2) as Hinstantiated. Goal_apply Hinstantiated.
Qed.


Lemma proof_of_act_var_bump_partial_solve_wit_4_pure : act_var_bump_partial_solve_wit_4_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat lazymatch goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.
  2: {
    prop_apply_p (store_int_range (&(s # struct "solver_t" ->ₛ "size")) n).
    Intros_p Hn.
    dump_pre_spatial.
    change Int.max_signed with 2147483647 in Hn.
    lia. }
  all: dump_pre_spatial.
  all: rewrite ?Zlength_replace_Znth by lia.
  all: lia.
Qed.


Lemma proof_of_clause_cmp_partial_solve_wit_6_pure : clause_cmp_partial_solve_wit_6_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_entailer_with ltac:(apply Zlength_nonneg).
Qed.


Lemma proof_of_clause_from_lit_return_wit_1 : clause_from_lit_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold tag_of_lit in *.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_new_entail_wit_2_split_goal_1 : clause_new_entail_wit_2_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  rewrite (sublist_split 0 (i + 1) i cn_words) by lia.
  rewrite (sublist_single 0 i cn_words) by lia.
  replace (i - 0) with i by lia.
  reflexivity.
Qed.


Lemma proof_of_clause_new_entail_wit_2 : clause_new_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_new_entail_wit_2_split_goal_1
    cn_n cn_F cn_A_arr cn_A_inst cn_M cn_words cn_sel cn_root
    watch_words0 watch_words1 i size c
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
    PreH11 PreH12 PreH13 PreH14 PreH15).
Qed.


Lemma proof_of_clause_new_which_implies_wit_2 : clause_new_which_implies_wit_2.
Proof.
LLM_pre_process ltac:(lia).
  copy_fact ( endvar = begin + Zlength cn_words * sizeof ( INT ) ) as H_endvar.
  change (sizeof(INT)) with 4 in *.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite H_endvar.
    replace (begin + Zlength cn_words * 4 - begin)
      with (Zlength cn_words * 4) by lia.
    rewrite Z.quot_mul by lia. reflexivity.
Qed.


Lemma proof_of_clause_remove_return_wit_1 : clause_remove_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_remove_close s is_learnt retval_8 retval_10 k_2 true true.
Qed.



Lemma proof_of_clause_simplify_return_wit_3 : clause_simplify_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH23 as Hinv.
  unfold clause_simplify_scan_inv in Hinv.
  destruct Hinv as (Hi & Halen & Hlits & Hcells & Hprefix).
  assert (Hhdr : 0 <= clause_hdr_word is_learnt (Zlength clause_words))
    by (apply clause_hdr_word_nonneg; apply Zlength_nonneg).
  rewrite zdiv_equiv in PreH18 by lia.
  rewrite clause_hdr_word_div2 in PreH18 by apply Zlength_nonneg.
  apply derivable1s_coq_prop_andp_r.
  2: { unfold clause_simplify_result, packed_lit_satisfying_value.
       left; split.
       - reflexivity.
       - exists i; split.
         + lia.
         + subst retval_3 current_value current_lit.
           rewrite replace_Znth_Znth in PreH1.
           unfold lit_sign_c in PreH12, PreH13 |- *.
           destruct (Z.odd (Znth i clause_words 0)); simpl in *; lia. }
  apply derivable1s_coq_prop_andp_r.
  2: { exact PreH21. }
  apply derivable1s_coq_prop_andp_r.
  2: { exact PreH22. }
  subst lits retval_3 current_value current_lit.
  rewrite replace_Znth_Znth.
  change (CharArray.full assigns_ptr n assigns0) with (CharArray.seg assigns_ptr 0 n assigns0).
  cancel.
  pose proof (IntArray.missing_i_merge_to_seg (clause_lits_addr c) 0 i (Zlength clause_words)
    (Znth i clause_words 0) clause_words ltac:(lia)) as Hm.
  rewrite Z.sub_0_r, replace_Znth_Znth in Hm.
  exact Hm.
Qed.


Lemma proof_of_clause_simplify_safety_wit_10 : clause_simplify_safety_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_simplify_hdr_word_safety.
Qed.


Lemma proof_of_lit_var_return_wit_2_zero_index : lit_var_return_wit_2_zero_index.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Z.sub_0_r.
  unfold lit_var_c in *.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2.
  assert (Hlo : 0 <= l / 2) by (apply Z.div_pos; lia).
  assert (Hhi : l / 2 < Zlength lv_assigns)
    by (apply Z.div_lt_upper_bound; lia).
  msat_manual_entailer_with ltac:(assumption).
Qed.


Lemma proof_of_order_select_entail_wit_10_1 : order_select_entail_wit_10_1.
Proof.
  msat_order_select_cursor_open. msat_order_select_orp_left.
  msat_order_select_cursor_ranges s cap sift_heap_now n size next x
    Hr1 Hr2 Hr3 Hr4 Hr5 Hr6.
Qed.



Lemma proof_of_order_select_entail_wit_13_3 : order_select_entail_wit_13_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Znth (next - 0) assigns0 0 <> 0 ) as H_Znth.
  bind_fact ( order_select_sift_inv n next x i heap0 sift_heap_before sift_heap_now
    sift_orderpos_now assigns0 trail0 qhead ) as H_sift.
  replace (next - 0) with next in * by lia.
  replace (child + 1 - 0) with (child + 1) in * by lia.
  replace (child - 0) with child in * by lia.
  set (hp := replace_Znth i x sift_heap_now).
  set (op := replace_Znth (Znth i hp 0) i sift_orderpos_now).
  assert (Hmoved : Znth i hp 0 = x).
  { subst hp. rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hloop : order_select_loop_inv n heap0 hp op assigns0 trail0 qhead).
  { subst op. rewrite Hmoved.
    eapply order_select_sift_close_assigned__order_select
      with (popped := next) (before := sift_heap_before);
      [ exact H_sift | exact H_Znth ]. }
  assert (Hheaplen : Zlength hp = Zlength sift_heap_now).
  { subst hp. rewrite Zlength_replace_Znth. reflexivity. }
  replace (Znth child sift_heap_now 0 - 0) with (Znth child sift_heap_now 0) by lia.
  replace (Znth (child + 1) sift_heap_now 0 - 0) with (Znth (child + 1) sift_heap_now 0) by lia.
  sep_apply_l_atomic (double_array_missing2_refold
    activity_ptr (Znth child sift_heap_now 0)
    (Znth (child + 1) sift_heap_now 0) n activity0
    ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply_l_atomic (IntArray.full_to_seg orderpos_ptr n op).
  sep_apply_l_atomic (IntArray.full_to_seg heap (Zlength sift_heap_now) hp).
  rewrite <- Hheaplen.
  sep_apply (Veci.rep_ptr_intro &(s # struct "solver_t" ->ₛ "order") heap hp cap _ _ _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(vec_buf_solve)).
  Exists hp op sift_seed_value_now sift_seed_shadow_now.
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
Qed.



Lemma proof_of_order_select_entail_wit_13_4 : order_select_entail_wit_13_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Znth (next - 0) assigns0 0 <> 0 ) as H_Znth.
  bind_fact ( order_select_sift_inv n next x i heap0 sift_heap_before sift_heap_now
    sift_orderpos_now assigns0 trail0 qhead ) as H_sift.
  replace (next - 0) with next in * by lia.
  replace (child - 0) with child in * by lia.
  set (hp := replace_Znth i x sift_heap_now).
  set (op := replace_Znth (Znth i hp 0) i sift_orderpos_now).
  assert (Hmoved : Znth i hp 0 = x).
  { subst hp. rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hloop : order_select_loop_inv n heap0 hp op assigns0 trail0 qhead).
  { subst op. rewrite Hmoved.
    eapply order_select_sift_close_assigned__order_select
      with (popped := next) (before := sift_heap_before);
      [ exact H_sift | exact H_Znth ]. }
  assert (Hheaplen : Zlength hp = Zlength sift_heap_now) by apply Zlength_replace_Znth.
  sep_apply_l_atomic (IntArray.full_to_seg orderpos_ptr n op).
  sep_apply_l_atomic (IntArray.full_to_seg heap (Zlength sift_heap_now) hp).
  rewrite <- Hheaplen.
  sep_apply (Veci.rep_ptr_intro &(s # struct "solver_t" ->ₛ "order") heap hp cap _ _ _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(vec_buf_solve)).
  Exists hp op sift_seed_value_now sift_seed_shadow_now.
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
Qed.



(* Already provided by the generated auto proof.
Lemma proof_of_order_select_safety_wit_29 : order_select_safety_wit_29.
Proof.
  msat_order_select_sift_child_bound size.
Qed.
*)


Lemma proof_of_order_select_safety_wit_30 : order_select_safety_wit_30.
Proof.
  msat_order_select_sift_child_bound size.
Qed.


Lemma proof_of_order_unassigned_which_implies_wit_3 : order_unassigned_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( order_unassigned_pre n v heap0 orderpos0 ) as H_order_unassigned_pre.
  bind_fact ( Znth v orderpos0 0 = -1 ) as H_Znth.
  pose proof H_order_unassigned_pre as Hun.
  destruct Hun as (Hwf & Hv & Htwon).
  pose proof (heap_wf_orderpos_length n
    {| mh_heap := heap0; mh_orderpos := orderpos0 |} Hwf) as Hoplen.
  cbn [mh_orderpos] in Hoplen.
  assert (Hmissing : Znth v orderpos0 (-1) = -1).
  { rewrite (Znth_indep orderpos0 v (-1) 0) by lia. exact H_Znth. }
  assert (Hinsert : order_heap_wf n (heap0 ++ v :: nil)
      (replace_Znth v (Zlength heap0) orderpos0)).
  { unfold order_heap_wf.
    change (heap_wf n
      {| mh_heap := heap0 ++ v :: nil;
         mh_orderpos := replace_Znth v (Zlength heap0) orderpos0 |}).
    apply (heap_wf_insert n
      {| mh_heap := heap0; mh_orderpos := orderpos0 |} v);
      cbn [mh_heap mh_orderpos]; assumption. }
  assert (Hpresent :
      Znth v (replace_Znth v (Zlength heap0) orderpos0) (-1) <> -1).
  { rewrite Znth_replace_Znth_Same by lia.
    pose proof (Zlength_nonneg heap0). lia. }
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold order_update_pre.
    split; [exact Hinsert |].
    split; [exact Hv | exact Hpresent].
Qed.


Lemma proof_of_order_update_entail_wit_3 : order_update_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (DoubleArray.seg_Zlength activity_ptr 0 n activity0).
  Intros_p Hactlen.
  sep_apply (Veci.rep_ptr_intro &(s # struct "solver_t" ->ₛ "order") p heap0 cap _ _ _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(vec_buf_solve)).
  bind_fact ( order_update_pre n v heap0 orderpos0 ) as H_order_update_pre.
  bind_fact ( 0 <= Znth (Znth v orderpos0 (-1)) heap0 0 ) as H_Znth.
  bind_fact ( Znth (Znth v orderpos0 (-1)) heap0 0 < n ) as H_Znth_2.
  pose proof H_order_update_pre as Hpre.
  unfold order_update_pre, order_heap_wf, heap_wf in Hpre.
  cbn in Hpre.
  destruct Hpre as ((Hoplen & _) & _).
  replace (v - 0) with v in * by lia.
  assert (Hiind : Znth v orderpos0 0 = Znth v orderpos0 (-1)).
  { apply Znth_indep. lia. }
  rewrite Hiind in *.
  replace (Znth v orderpos0 (-1) - 0)
    with (Znth v orderpos0 (-1)) in * by lia.
  assert (Hxind :
    Znth (Znth v orderpos0 (-1)) heap0 0 =
    Znth (Znth v orderpos0 (-1)) heap0 (-1)).
  { apply Znth_indep. lia. }
  rewrite Hxind in *.
  pose proof (order_update_loop_inv_init n v
    (Znth v orderpos0 (-1))
    (Znth (Znth v orderpos0 (-1)) heap0 (-1))
    heap0 orderpos0 H_order_update_pre eq_refl eq_refl) as Hinit.
  destruct Hinit as (Hirange & Hxv & Hinv).
  destruct (Z.eq_dec (Znth v orderpos0 (-1)) 0) as [Hi0|Hi0].
  - assert (Hparent0 :
      (Znth v orderpos0 (-1) - 1) ÷ 2 = 0).
    { rewrite Hi0. reflexivity. }
    assert (Hzeroind : Znth 0 heap0 0 = Znth 0 heap0 (-1)).
    { apply Znth_indep. rewrite Hi0 in Hirange. lia. }
    assert (Hzero_lo : 0 <= Znth 0 heap0 (-1)).
    { replace (Znth 0 heap0 (-1))
        with (Znth (Znth v orderpos0 (-1)) heap0 (-1)).
      - exact H_Znth.
      - rewrite Hi0. reflexivity. }
    assert (Hzero_hi : Znth 0 heap0 (-1) < n).
    { replace (Znth 0 heap0 (-1))
        with (Znth (Znth v orderpos0 (-1)) heap0 (-1)).
      - exact H_Znth_2.
      - rewrite Hi0. reflexivity. }
    Left.
    Exists heap0 orderpos0.
    rewrite Hparent0.
    replace (0 - 0) with 0 by lia.
    rewrite Hzeroind.
    split_pure_spatial.
    + cancel (DoubleArray.seg activity_ptr 0 n activity0).
      cancel.
    + split_pures; dump_pre_spatial; solve [auto | lia].
  - assert (Hparent_lo :
      0 <= (Znth v orderpos0 (-1) - 1) ÷ 2).
    { rewrite zdiv_equiv by lia. apply Z.div_pos; lia. }
    assert (Hparent_lt_i :
      (Znth v orderpos0 (-1) - 1) ÷ 2 <
      Znth v orderpos0 (-1)).
    { rewrite zdiv_equiv by lia. apply Z.div_lt_upper_bound; lia. }
    pose proof Hinv as Hinv_copy.
    unfold order_update_loop_inv in Hinv_copy.
    destruct Hinv_copy as (_ & _ & Hhole).
    assert (Hparent_range :
      0 <= Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 (-1) < n).
    { apply (order_heap_one_hole_cell_range n heap0
        (Znth (Znth v orderpos0 (-1)) heap0 (-1))
        (Znth v orderpos0 (-1)) heap0 orderpos0
        ((Znth v orderpos0 (-1) - 1) ÷ 2) Hhole); lia. }
    assert (Hparent_ind :
      Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 0 =
      Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 (-1)).
    { apply Znth_indep. lia. }
    assert (Hx_ne_parent :
      Znth (Znth v orderpos0 (-1)) heap0 (-1) <>
      Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 (-1)).
    { apply (order_heap_one_hole_x_neq_cell__order_update n heap0
        (Znth (Znth v orderpos0 (-1)) heap0 (-1))
        (Znth v orderpos0 (-1)) heap0 orderpos0
        ((Znth v orderpos0 (-1) - 1) ÷ 2) Hhole); lia. }
    Right.
    Exists heap0 orderpos0.
    cancel;
      try replace
        ((Znth v orderpos0 (-1) - 1) ÷ 2 - 0)
        with ((Znth v orderpos0 (-1) - 1) ÷ 2) by lia;
      try rewrite Hparent_ind;
      try lia;
      try exact Hparent_range;
      try exact Hx_ne_parent.
    sep_apply (double_array_seg_split_to_missing2__order_select
      activity_ptr
      (Znth (Znth v orderpos0 (-1)) heap0 (-1))
      (Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 (-1))
      n activity0 (conj H_Znth H_Znth_2) Hparent_range Hx_ne_parent).
    replace (Znth (Znth v orderpos0 (-1)) heap0 (-1) - 0)
      with (Znth (Znth v orderpos0 (-1)) heap0 (-1)) by lia.
    replace (Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 (-1) - 0)
      with (Znth ((Znth v orderpos0 (-1) - 1) ÷ 2) heap0 (-1)) by lia.
    msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_solver_reducedb_entail_wit_2_2 : solver_reducedb_entail_wit_2_2.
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



Lemma proof_of_solver_reducedb_partial_solve_wit_11_pure : solver_reducedb_partial_solve_wit_11_pure.
Proof.
  msat_reducedb_hdr_word_range_pure.
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_26_pure : solver_reducedb_partial_solve_wit_26_pure.
Proof.
 msat_reducedb_state_pure.
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_34_pure : solver_reducedb_partial_solve_wit_34_pure.
Proof.
  msat_reducedb_first_lit_bounds_pure.
Qed.


Lemma proof_of_solver_reducedb_which_implies_wit_6 : solver_reducedb_which_implies_wit_6.
Proof.
  msat_reducedb_focus_head_clause.
Qed.


Lemma proof_of_sortrnd_entail_wit_4 : sortrnd_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( retval < 0 ) as H_retval.
  bind_fact ( learnt_cmp_result srt_db srt_activities pivot (Znth (j - 0) current 0) retval ) as H_learnt_cmp_result.
  bind_fact ( sortrnd_right_scan_inv srt_db srt_activities srt_origin current size pivot i (j + 1) ) as
    H_sortrnd_right_scan_inv.
  bind_fact ( Zlength current = size ) as H_Zlength.
  bind_fact ( 0 <= j ) as H_j.
  bind_fact ( j < size ) as H_j_2.
  rewrite ?Z.sub_0_r in *.
  pose proof
    (sortrnd_right_scan_step__sortrnd
       _ _ _ _ _ _ _ _ _ H_sortrnd_right_scan_inv H_learnt_cmp_result H_retval H_Zlength
       H_j H_j_2) as [Hb Hinv].
  rewrite H_Zlength in Hinv.
  replace (j - 1 + 1) with j by lia.
  Exists seed_value_now seed_shadow_now.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_sortrnd_entail_wit_6 : sortrnd_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( i < j ) as H_i.
  bind_fact ( retval >= 0 ) as H_retval.
  bind_fact ( learnt_cmp_result srt_db srt_activities pivot (Znth (j - 0) current 0) retval ) as H_learnt_cmp_result.
  bind_fact ( sortrnd_right_scan_inv srt_db srt_activities srt_origin current size pivot i (j + 1) ) as
    H_sortrnd_right_scan_inv.
  bind_fact ( Zlength current = size ) as H_Zlength.
  bind_fact ( 0 <= i ) as H_i_2.
  bind_fact ( i < size ) as H_i_3.
  bind_fact ( 0 <= j ) as H_j.
  bind_fact ( j < size ) as H_j_2.
  rewrite ?Z.sub_0_r in *.
  pose proof
    (sortrnd_swap_preserves_partition_inv__sortrnd
       _ _ _ _ _ _ _ _ _ H_sortrnd_right_scan_inv H_learnt_cmp_result H_retval H_i H_Zlength
       H_i_2 H_i_3 H_j H_j_2) as Hinv.
  sep_apply_l_atomic
    (PtrArray.full_to_seg array size
       (replace_Znth j (Znth i current 0)
          (replace_Znth i (Znth j current 0) current))).
  sep_apply (store_ptr_undef_store_ptr (&( "tmp"))).
  Exists (replace_Znth j (Znth i current 0)
       (replace_Znth i (Znth j current 0) current)) seed_value_now seed_shadow_now.
  rewrite !Zlength_replace_Znth.
  split_pure_spatial.
  - msat_cancel_sound; lazymatch goal with |- ?A |-- ?B => unify A B; change (A |-- A) end; cancel.
  - split_pures; dump_pre_spatial; solve [auto | lia].
Qed.

Lemma proof_of_order_select_safety_wit_31 : order_select_safety_wit_31.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : order_select_sift_inv _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [Hcap [_ [_ [_ [_ [_ [_ Hhole]]]]]]]
  end.
  destruct Hhole as [_ [Hlen [_ [_ [Hnd [Hall _]]]]]].
  rewrite Forall_forall in Hall.
  pose proof (NoDup_Z_bounded_length _ n ltac:(lia) Hnd Hall) as Hbound.
  rewrite <- Zlength_correct in Hbound.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_order_select_safety_wit_35 : order_select_safety_wit_35.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : order_select_sift_inv _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [Hcap [_ [_ [_ [_ [_ [_ Hhole]]]]]]]
  end.
  destruct Hhole as [_ [Hlen [_ [_ [Hnd [Hall _]]]]]].
  rewrite Forall_forall in Hall.
  pose proof (NoDup_Z_bounded_length _ n ltac:(lia) Hnd Hall) as Hbound.
  rewrite <- Zlength_correct in Hbound.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_order_select_safety_wit_39 : order_select_safety_wit_39.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : order_select_sift_inv _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [Hcap [_ [_ [_ [_ [_ [_ Hhole]]]]]]]
  end.
  destruct Hhole as [_ [Hlen [_ [_ [Hnd [Hall _]]]]]].
  rewrite Forall_forall in Hall.
  pose proof (NoDup_Z_bounded_length _ n ltac:(lia) Hnd Hall) as Hbound.
  rewrite <- Zlength_correct in Hbound.
  split_pures; dump_pre_spatial; lia.
Qed.
