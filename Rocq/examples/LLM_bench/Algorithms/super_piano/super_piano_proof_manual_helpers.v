From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.super_piano Require Import super_piano_goal.
From SimpleC.EE.LLM_bench.Algorithms.super_piano Require Import super_piano_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_lib.
Local Open Scope sac.

Require Import AUXLib.MonotonicList.

Ltac piano_cancel :=
  elim_emp; sepcon_right_assoc;
  repeat match goal with
  | |- ?P ** _ |-- _ => progress (cancel P)
  | |- ?P |-- ?P => cancel
  end; try cancel.

Ltac piano_split_pures :=
  repeat match goal with |- _ |-- ?A && ?B =>
    _assert_pure A; _assert_pure B; apply _derivable1_andp_intros end.

Ltac piano_input_bounds :=
  match goal with Hlo : Forall (Z.le (-1000)) ?l, Hhi : Forall (Z.ge 1000) ?l,
    Hlen : Zlength ?l = ?n |- _ =>
    assert (InputBounds : forall idx, 0 <= idx < n -> -1000 <= Znth idx l 0 <= 1000) by
      (intros idx Hi; pose proof (proj1 (Forall_Znth _ 0 l) Hlo idx ltac:(lia));
       pose proof (proj1 (Forall_Znth _ 0 l) Hhi idx ltac:(lia)); lia)
  end.

Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_lib.
Ltac piano_normalize_nodes :=
  repeat match goal with H : NodeArrays ?ns ?vs ?ss ?ls ?hs ?bs |- _ =>
    is_var ns; progress rewrite (piano_nodes_eq ns vs ss ls hs bs H) in * end.
Ltac piano_current_length :=
  match goal with H : NodeArrays ?ns ?vs ?ss ?ls ?hs ?bs |- ?P |-- _ =>
    match P with context [IntArray.full ?ptr ?cap vs] =>
      let Hv := fresh "Hvalues_length" in
      prop_apply (IntArray.full_Zlength ptr cap vs); Intros_p Hv;
      let Hn := fresh "Hnodes_length" in
      pose proof (piano_arrays_length ns vs ss ls hs bs H) as Hn;
      unfold PianoSwap in Hn; rewrite ?Zlength_replace_Znth in Hn
    end
  end.
Ltac piano_read_nodes :=
  repeat match goal with H : NodeArrays ?ns ?vs ?ss ?ls ?hs ?bs |- _ =>
    match goal with Hr : Znth ?i vs 0 < _ |- _ =>
      let Hv := fresh "Hread" in
      pose proof (proj1 (piano_arrays_read ns vs ss ls hs bs i H)) as Hv;
      progress rewrite Hv in Hr
    | Hr : _ < Znth ?i vs 0 |- _ =>
      let Hv := fresh "Hread" in
      pose proof (proj1 (piano_arrays_read ns vs ss ls hs bs i H)) as Hv;
      progress rewrite Hv in Hr
    | Hr : Znth ?i vs 0 >= _ |- _ =>
      let Hv := fresh "Hread" in
      pose proof (proj1 (piano_arrays_read ns vs ss ls hs bs i H)) as Hv;
      progress rewrite Hv in Hr
    | Hr : _ >= Znth ?i vs 0 |- _ =>
      let Hv := fresh "Hread" in
      pose proof (proj1 (piano_arrays_read ns vs ss ls hs bs i H)) as Hv;
      progress rewrite Hv in Hr
    end
  end.




Lemma proof_of_build_prefix_safety_wit_6 : build_prefix_safety_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hpref_bound : (-1000) * i <= Znth i pref 0 <= 1000 * i).
  {
    eapply PrefixArrayPrefix_entry_abs_bound; [exact PreH7 | | lia].
    intros idx Hidx.
    apply InputBounds.
    lia.
  }
  assert (Hl_bound : -1000 <= Znth i l 0 <= 1000) by (apply InputBounds; lia).
  replace (i - 0) with i by lia.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_build_prefix_entail_wit_1 : build_prefix_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists (0 :: nil).
  split_pure_spatial.
  - sep_apply (IntArray.seg_single pre 0 0).
    replace (0 + 1) with 1 by lia. piano_cancel.
  - piano_split_pures; dump_pre_spatial; try assumption; try lia.
    unfold PrefixArrayPrefix. repeat split; cbn; try lia.
Qed.

Lemma proof_of_build_prefix_entail_wit_2 : build_prefix_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists (app pref (cons (((Znth (i - 0) pref 0) + (Znth i l 0))) nil)).
  split_pure_spatial.
  - piano_cancel.
  - split_pures.
    all: try (dump_pre_spatial; try assumption; try lia; try (simpl; reflexivity)).
    match goal with
    | Hpref : PrefixArrayPrefix l pref i |- _ =>
        unfold PrefixArrayPrefix in Hpref |- *;
        destruct Hpref as [Hpref_len [Hpref_zero Hpref_step]]
    end.
    repeat split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite app_Znth1 by (rewrite Hpref_len; lia).
      exact Hpref_zero.
    + intros j Hj.
      assert (Hj_cases : j < i \/ j = i) by lia.
      destruct Hj_cases as [Hj_lt | Hj_eq].
      * rewrite app_Znth1 by (rewrite Hpref_len; lia).
        rewrite app_Znth1 by (rewrite Hpref_len; lia).
        apply Hpref_step; lia.
      * subst j.
        rewrite app_Znth2 by (rewrite Hpref_len; lia).
        rewrite Hpref_len.
        rewrite app_Znth1 by (rewrite Hpref_len; lia).
        replace (i + 1 - (i + 1)) with 0 by lia.
        replace (i - 0) with i by lia.
        simpl.
        reflexivity.
Qed.

Lemma proof_of_build_prefix_return_wit_1 : build_prefix_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hi_eq : i = n) by lia.
  Exists pref.
  subst i.
  split_pure_spatial.
  - rewrite (IntArray.undef_seg_empty pre (n + 1)).
    cancel (IntArray.full arr n l).
    sep_apply (IntArray.seg_to_full pre 0 (n + 1) pref).
    replace (pre + 0 * sizeof(INT)) with pre by lia.
    replace (n + 1 - 0) with (n + 1) by lia.
    cancel.
  - dump_pre_spatial. apply PrefixSums_recurrence.
    replace (Zlength l) with n by lia. assumption.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_3 : build_sparse_argmax_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (i = len * 17) by lia. subst i.
  Exists table.
  split_pure_spatial.
  - unfold IntArray.full.
    rewrite (IntArray.undef_seg_empty st (len * 17)).
    cancel (IntArray.seg pre 0 len ps).
    cancel (IntArray.seg st 0 (len * 17) table).
    cancel.
  - split_pures; dump_pre_spatial; try lia; apply piano_sparse_base_start.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_4 : build_sparse_argmax_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength st (len * 17) (replace_Znth (i * 17) i table)).
  Intros_p Hlen. rewrite Zlength_replace_Znth in Hlen.
  Exists (replace_Znth (i * 17) i table).
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    eapply piano_sparse_base_step; eauto; unfold ST_LEVELS; lia.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_5 : build_sparse_argmax_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (i = len) by lia. subst i.
  Exists table.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: try reflexivity.
    eapply piano_sparse_base_complete; eassumption.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_7 : build_sparse_argmax_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (piano_sparse_read ps table len level i half width
    ltac:(unfold ST_LEVELS; lia) PreH6 PreH7 ltac:(lia) PreH1 PreH13) as [Ha Hb].
  unfold ST_LEVELS in Ha, Hb.
  apply piano_argmax_view in Ha, Hb. destruct Ha as [Ha _], Hb as [Hb _].
  unfold ST_LEVELS in Ha, Hb.
  Exists table.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_8_1 : build_sparse_argmax_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength st (len * 17)
    (replace_Znth (i * 17 + level) a table)).
  Intros_p Hlen. rewrite Zlength_replace_Znth in Hlen.
  pose proof (piano_sparse_read ps table len level i half width
    ltac:(unfold ST_LEVELS; lia) PreH6 PreH7 ltac:(lia) PreH12 PreH19) as [Ha Hb].
  unfold ST_LEVELS in Ha, Hb.
  rewrite <- PreH13 in Ha. rewrite <- PreH14 in Hb.
  assert (Hbest : RangeArgmax ps i (i + Power2 level - 1) a).
  { rewrite <- PreH7. eapply piano_argmax_left with (a_hi := i + half - 1) (b_lo := i + half);
      eauto; lia. }
  Exists (replace_Znth (i * 17 + level) a table).
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    eapply piano_sparse_write; eauto; unfold ST_LEVELS; lia.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_8_2 : build_sparse_argmax_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength st (len * 17)
    (replace_Znth (i * 17 + level) c table)).
  Intros_p Hlen. rewrite Zlength_replace_Znth in Hlen.
  pose proof (piano_sparse_read ps table len level i half width
    ltac:(unfold ST_LEVELS; lia) PreH6 PreH7 ltac:(lia) PreH12 PreH19) as [Ha Hb].
  unfold ST_LEVELS in Ha, Hb.
  rewrite <- PreH13 in Ha. rewrite <- PreH14 in Hb.
  assert (Hbest : RangeArgmax ps i (i + Power2 level - 1) c).
  { rewrite <- PreH7. eapply piano_argmax_right with (a_hi := i + half - 1) (b_lo := i + half);
      eauto; lia. }
  Exists (replace_Znth (i * 17 + level) c table).
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    eapply piano_sparse_write; eauto; unfold ST_LEVELS; lia.
Qed.

Lemma proof_of_build_sparse_argmax_entail_wit_9 : build_sparse_argmax_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (Power2_step level ltac:(lia)) as Hpow.
  pose proof (piano_power_bound level ltac:(lia)) as Hbound.
  Exists table.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: try (replace (level + 1 - 1) with level by lia; lia).
    eapply piano_sparse_level_complete; eauto; unfold ST_LEVELS; lia.
Qed.

Lemma proof_of_build_sparse_argmax_return_wit_1 : build_sparse_argmax_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (level = ST_LEVELS) by (unfold ST_LEVELS; lia). subst level.
  Exists table.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    apply piano_sparse_complete; assumption.
Qed.

Lemma proof_of_query_argmax_entail_wit_1 : query_argmax_entail_wit_1.
Proof. LLM_pre_process ltac:(lia || nia || int_auto). Qed.

Lemma proof_of_query_argmax_entail_wit_2 : query_argmax_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (piano_query_next_level len lo hi level width
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH9 PreH1) as Hnext.
  pose proof (Power2_step level ltac:(lia)) as Hpow.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: unfold ST_LEVELS in *; lia.
Qed.

Lemma proof_of_query_argmax_entail_wit_3 : query_argmax_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (PreH12 lo level ltac:(lia) ltac:(unfold ST_LEVELS; lia) ltac:(lia)) as Ha.
  pose proof (PreH12 (hi - width + 1) level ltac:(lia) ltac:(unfold ST_LEVELS; lia) ltac:(lia)) as Hb.
  apply piano_argmax_view in Ha, Hb. destruct Ha as [Ha _], Hb as [Hb _].
  unfold ST_LEVELS in Ha, Hb.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_query_argmax_return_wit_1 : query_argmax_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (piano_sparse_query ps st_slots len lo hi level width
    ltac:(lia) ltac:(lia) ltac:(unfold ST_LEVELS; lia) PreH9
    ltac:(lia) ltac:(lia) ltac:(lia) PreH19) as Hresult.
  unfold ST_LEVELS in Hresult.
  rewrite <- PreH13, <- PreH14 in Hresult.
  destruct (Z.geb_spec (Znth a ps 0) (Znth c ps 0)); try lia.
  pose proof (proj1 (piano_argmax_view _ _ _ _) Hresult) as [Hbounds _].
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_query_argmax_return_wit_2 : query_argmax_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (piano_sparse_query ps st_slots len lo hi level width
    ltac:(lia) ltac:(lia) ltac:(unfold ST_LEVELS; lia) PreH9
    ltac:(lia) ltac:(lia) ltac:(lia) PreH19) as Hresult.
  unfold ST_LEVELS in Hresult.
  rewrite <- PreH13, <- PreH14 in Hresult.
  destruct (Z.geb_spec (Znth a ps 0) (Znth c ps 0)); try lia.
  pose proof (proj1 (piano_argmax_view _ _ _ _) Hresult) as [Hbounds _].
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_piano_set_node_return_wit_1_split_goal_1 : piano_set_node_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply piano_arrays_set; eassumption.
Qed.

Lemma proof_of_piano_set_node_return_wit_1 : piano_set_node_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_piano_set_node_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_piano_swap_node_return_wit_1_split_goal_1 : piano_swap_node_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply piano_arrays_swap; eassumption.
Qed.

Lemma proof_of_piano_swap_node_return_wit_1 : piano_swap_node_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_piano_swap_node_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_frontier_top_value_return_wit_1_split_goal_1 : frontier_top_value_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with H : NodeArrays ?slots ?vals ?starts ?los ?his ?bests |- _ =>
    pose proof (piano_arrays_read slots vals starts los his bests 0 H) as (Hv & Hs & Hl & Hh & Hb)
  end.
  unfold heap_top_value, heap_top_start, heap_top_lo, heap_top_hi, heap_top_best, heap_top_node.
  assumption.
Qed.

Lemma proof_of_frontier_top_value_return_wit_1 : frontier_top_value_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_frontier_top_value_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_frontier_top_start_return_wit_1_split_goal_1 : frontier_top_start_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with H : NodeArrays ?slots ?vals ?starts ?los ?his ?bests |- _ =>
    pose proof (piano_arrays_read slots vals starts los his bests 0 H) as (Hv & Hs & Hl & Hh & Hb)
  end.
  unfold heap_top_value, heap_top_start, heap_top_lo, heap_top_hi, heap_top_best, heap_top_node.
  assumption.
Qed.

Lemma proof_of_frontier_top_start_return_wit_1 : frontier_top_start_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_frontier_top_start_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_frontier_top_lo_return_wit_1_split_goal_1 : frontier_top_lo_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with H : NodeArrays ?slots ?vals ?starts ?los ?his ?bests |- _ =>
    pose proof (piano_arrays_read slots vals starts los his bests 0 H) as (Hv & Hs & Hl & Hh & Hb)
  end.
  unfold heap_top_value, heap_top_start, heap_top_lo, heap_top_hi, heap_top_best, heap_top_node.
  assumption.
Qed.

Lemma proof_of_frontier_top_lo_return_wit_1 : frontier_top_lo_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_frontier_top_lo_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_frontier_top_hi_return_wit_1_split_goal_1 : frontier_top_hi_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with H : NodeArrays ?slots ?vals ?starts ?los ?his ?bests |- _ =>
    pose proof (piano_arrays_read slots vals starts los his bests 0 H) as (Hv & Hs & Hl & Hh & Hb)
  end.
  unfold heap_top_value, heap_top_start, heap_top_lo, heap_top_hi, heap_top_best, heap_top_node.
  assumption.
Qed.

Lemma proof_of_frontier_top_hi_return_wit_1 : frontier_top_hi_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_frontier_top_hi_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_frontier_top_best_return_wit_1_split_goal_1 : frontier_top_best_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with H : NodeArrays ?slots ?vals ?starts ?los ?his ?bests |- _ =>
    pose proof (piano_arrays_read slots vals starts los his bests 0 H) as (Hv & Hs & Hl & Hh & Hb)
  end.
  unfold heap_top_value, heap_top_start, heap_top_lo, heap_top_hi, heap_top_best, heap_top_node.
  assumption.
Qed.

Lemma proof_of_frontier_top_best_return_wit_1 : frontier_top_best_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_frontier_top_best_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_frontier_pop_only_entail_wit_1 : frontier_pop_only_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite (piano_arrays_node (PianoNodes vals starts los his bests)
    vals starts los his bests (size - 1) PreH7) in PreH1.
  Exists (replace_Znth 0 (Znth (size - 1) (PianoNodes vals starts los his bests) default_node)
      (PianoNodes vals starts los his bests)) vals_out starts_out los_out his_out bests_out.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    assert (Hsize_pop : 1 < size <= Zlength (PianoNodes vals starts los his bests)).
    { split.
      - clear -PreH2 PreH3; lia.
      - rewrite <- PreH6 in PreH4; exact PreH4. }
    exact (piano_pop_start (PianoNodes vals starts los his bests) size Hsize_pop PreH8).
Qed.

Lemma proof_of_frontier_pop_only_entail_wit_2_1 : frontier_pop_only_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    replace (index * 2 + 1 + 1) with (index * 2 + 2) in * by lia.
    apply piano_selected_right; auto; try lia.

Qed.

Lemma proof_of_frontier_pop_only_entail_wit_2_2 : frontier_pop_only_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    replace (index * 2 + 1 + 1) with (index * 2 + 2) in * by lia.
    apply piano_selected_left; auto; try lia.
    all: first [left; lia | right; assumption].
Qed.

Lemma proof_of_frontier_pop_only_entail_wit_2_3 : frontier_pop_only_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    replace (index * 2 + 1 + 1) with (index * 2 + 2) in * by lia.
    apply piano_selected_left; auto; try lia.
    all: first [left; lia | right; assumption].
Qed.

Lemma proof_of_frontier_pop_only_entail_wit_3 : frontier_pop_only_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  Exists (PianoSwap current index selected) vals_out starts_out los_out his_out bests_out.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    apply piano_pop_swap; auto; lia.
Qed.

Lemma proof_of_frontier_pop_only_return_wit_1 : frontier_pop_only_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (size = 1) by lia. subst size.
  assert (Hlen_single : 1 <= Zlength (PianoNodes vals starts los his bests)).
  { rewrite <- PreH5 in PreH3; exact PreH3. }
  pose proof (piano_pop_singleton (PianoNodes vals starts los his bests) Hlen_single) as [Hheap Hpop].
  Exists (PianoNodes vals starts los his bests) vals starts los his bests.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_frontier_pop_only_return_wit_2 : frontier_pop_only_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  assert (Hstop : index * 2 + 1 >= size - 1 \/ exists sel,
    0 <= sel < size - 1 /\ PianoHeapSelected current (size - 1) index sel /\
    node_value (Znth sel current default_node) <= node_value (Znth index current default_node)).
  { left; lia. }
  pose proof (piano_pop_finish (PianoNodes vals starts los his bests) current size index
    ltac:(lia) ltac:(lia) ltac:(eassumption) Hstop) as [Hheap Hpop].
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: first [exact Hpop | exact (eq_trans (eq_sym Hnodes_length) Hvalues_length)].
Qed.

Lemma proof_of_frontier_pop_only_return_wit_3 : frontier_pop_only_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  assert (Hstop : index * 2 + 1 >= size - 1 \/ exists sel,
    0 <= sel < size - 1 /\ PianoHeapSelected current (size - 1) index sel /\
    node_value (Znth sel current default_node) <= node_value (Znth index current default_node)).
  { right; exists selected; split; [lia|]. split; [assumption|]. apply Z.ge_le; exact PreH1. }
  pose proof (piano_pop_finish (PianoNodes vals starts los his bests) current size index
    ltac:(lia) ltac:(lia) ltac:(eassumption) Hstop) as [Hheap Hpop].
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: first [exact Hpop | exact (eq_trans (eq_sym Hnodes_length) Hvalues_length)].
Qed.

Lemma proof_of_frontier_pop_only_partial_solve_wit_11_pure : frontier_pop_only_partial_solve_wit_11_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_frontier_push_entail_wit_1 : frontier_push_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists (replace_Znth size (mkNode value start lo hi best)
    (PianoNodes vals starts los his bests)) vals_out starts_out los_out his_out bests_out.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    assert (Hsize_push : 0 <= size < Zlength (PianoNodes vals starts los his bests)).
    { split; [exact PreH2|]. rewrite <- PreH4 in PreH3; exact PreH3. }
    apply piano_push_start; assumption.
Qed.

Lemma proof_of_frontier_push_entail_wit_2 : frontier_push_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (heap_parent_positive_bounds__push_sift_up child size ltac:(lia) ltac:(lia)) as Hp.
  unfold heap_parent in Hp.
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_frontier_push_entail_wit_3 : frontier_push_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  assert (Hparent : parent = heap_parent child) by (unfold heap_parent; assumption).
  Exists (PianoSwap current parent child) vals_out starts_out los_out his_out bests_out.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    rewrite Hparent. apply piano_push_swap; auto; try lia.
    rewrite <- Hparent. assumption.
Qed.

Lemma proof_of_frontier_push_return_wit_1 : frontier_push_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  assert (Hstop : child = 0 \/ node_value (Znth child current default_node) <=
    node_value (Znth (heap_parent child) current default_node)).
  { left; lia. }
  pose proof (piano_push_finish (PianoNodes vals starts los his bests) current size child
    (mkNode value start lo hi best) ltac:(lia) ltac:(lia) ltac:(eassumption) Hstop) as [Hheap Hperm].
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: try (rewrite <- Hnodes_length; exact Hvalues_length).
    all: first [exact Hperm | exact (eq_trans (eq_sym Hnodes_length) Hvalues_length)].
Qed.

Lemma proof_of_frontier_push_return_wit_2 : frontier_push_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes. piano_current_length. piano_read_nodes.
  assert (Hstop : child = 0 \/ node_value (Znth child current default_node) <=
    node_value (Znth (heap_parent child) current default_node)).
  { right. unfold heap_parent. rewrite <- PreH8. apply Z.ge_le. exact PreH1. }
  pose proof (piano_push_finish (PianoNodes vals starts los his bests) current size child
    (mkNode value start lo hi best) ltac:(lia) ltac:(lia) ltac:(eassumption) Hstop) as [Hheap Hperm].
  Exists current vals_cur starts_cur los_cur his_cur bests_cur.
  split_pure_spatial.
  - piano_cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: try (rewrite <- Hnodes_length; exact Hvalues_length).
    all: first [exact Hperm | exact (eq_trans (eq_sym Hnodes_length) Hvalues_length)].
Qed.

Lemma proof_of_frontier_push_partial_solve_wit_4_pure : frontier_push_partial_solve_wit_4_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_build_initial_frontier_safety_wit_24 : build_initial_frontier_safety_wit_24.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength pre (n + 1) ps). Intros_p Hlen.
  assert (Hb : forall j, 0 <= j <= n -> -100000000 <= Znth j ps 0 <= 100000000).
  { intros j Hj.
    pose proof (proj1 (Forall_Znth _ 0 ps) PreH18 j ltac:(lia)).
    pose proof (proj1 (Forall_Znth _ 0 ps) PreH19 j ltac:(lia)). lia. }
  pose proof (Hb retval ltac:(lia)). pose proof (Hb (start - 1) ltac:(lia)).
  piano_split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_build_initial_frontier_safety_wit_27 : build_initial_frontier_safety_wit_27.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength pre (n + 1) ps). Intros_p Hlen.
  assert (Hb : forall j, 0 <= j <= n -> -100000000 <= Znth j ps 0 <= 100000000).
  { intros j Hj.
    pose proof (proj1 (Forall_Znth _ 0 ps) PreH18 j ltac:(lia)).
    pose proof (proj1 (Forall_Znth _ 0 ps) PreH19 j ltac:(lia)). lia. }
  pose proof (Hb retval ltac:(lia)). pose proof (Hb (start - 1) ltac:(lia)).
  piano_split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_build_initial_frontier_entail_wit_3 : build_initial_frontier_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (i = cap) by lia. subst i.
  prop_apply (IntArray.seg_Zlength heap_value 0 cap vals). Intros_p H_vals.
  prop_apply (IntArray.seg_Zlength heap_start 0 cap starts). Intros_p H_starts.
  prop_apply (IntArray.seg_Zlength heap_lo 0 cap los). Intros_p H_los.
  prop_apply (IntArray.seg_Zlength heap_hi 0 cap his). Intros_p H_his.
  prop_apply (IntArray.seg_Zlength heap_best 0 cap bests). Intros_p H_bests.
  assert (Hnodes : NodeArrays (PianoNodes vals starts los his bests)
    vals starts los his bests) by (apply piano_nodes_wf; lia).
  pose proof (piano_arrays_length _ _ _ _ _ _ Hnodes) as Hnodeslen.
  Exists (PianoNodes vals starts los his bests) vals starts los his bests.
  split_pure_spatial.
  - rewrite !IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full heap_value 0 cap vals).
    sep_apply (IntArray.seg_to_full heap_start 0 cap starts).
    sep_apply (IntArray.seg_to_full heap_lo 0 cap los).
    sep_apply (IntArray.seg_to_full heap_hi 0 cap his).
    sep_apply (IntArray.seg_to_full heap_best 0 cap bests).
    replace (cap - 0) with cap by lia.
    replace (heap_value + 0 * sizeof(INT)) with heap_value by lia.
    replace (heap_start + 0 * sizeof(INT)) with heap_start by lia.
    replace (heap_lo + 0 * sizeof(INT)) with heap_lo by lia.
    replace (heap_hi + 0 * sizeof(INT)) with heap_hi by lia.
    replace (heap_best + 0 * sizeof(INT)) with heap_best by lia.
    piano_cancel.
  - piano_split_pures; dump_pre_spatial; auto; try (timeout 2 lia).
    + rewrite Zsublist_nil by lia; apply piano_initial_empty.
    + rewrite Z.sub_0_r in H_vals. exact (eq_trans (eq_sym Hnodeslen) H_vals).
    + apply piano_heap_from_order; [pose proof (Zlength_nonneg (PianoNodes vals starts los his bests)); lia|].
      intros child H; lia.
Qed.

Lemma proof_of_build_initial_frontier_entail_wit_4_1 : build_initial_frontier_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength pre (n + 1) ps). Intros_p Hpslen.
  assert (Hnode : ValidNodeFields ps n L0 R_2
    (Znth retval ps 0 - Znth (start-1) ps 0) start (start+L0-1) (n) retval).
  { eapply piano_initial_node; try eassumption; try reflexivity; try lia.
    all: rewrite Z.min_l; lia. }
  piano_normalize_nodes.
  unfold FrontierPushFields, FrontierPushPrefix in PreH4. destruct PreH4 as [_ Hperm].
  Exists slots_out vals_out starts_out los_out his_out bests_out.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures; dump_pre_spatial; try assumption; try lia.
    eapply piano_initial_step with (nodes := sublist 0 size slots)
      (nd := mkNode (Znth retval ps 0 - Znth (start-1) ps 0) start (start+L0-1) (n) retval);
      eauto; cbn; try lia.
    all: rewrite Z.min_l; lia.
Qed.

Lemma proof_of_build_initial_frontier_entail_wit_4_2 : build_initial_frontier_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength pre (n + 1) ps). Intros_p Hpslen.
  assert (Hnode : ValidNodeFields ps n L0 R_2
    (Znth retval ps 0 - Znth (start-1) ps 0) start (start+L0-1) (start+R_2-1) retval).
  { eapply piano_initial_node; try eassumption; try reflexivity; try lia.
    all: rewrite Z.min_r; lia. }
  piano_normalize_nodes.
  unfold FrontierPushFields, FrontierPushPrefix in PreH4. destruct PreH4 as [_ Hperm].
  Exists slots_out vals_out starts_out los_out his_out bests_out.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures; dump_pre_spatial; try assumption; try lia.
    eapply piano_initial_step with (nodes := sublist 0 size slots)
      (nd := mkNode (Znth retval ps 0 - Znth (start-1) ps 0) start (start+L0-1) (start+R_2-1) retval);
      eauto; cbn; try lia.
    all: rewrite Z.min_r; lia.
Qed.

Lemma proof_of_build_initial_frontier_return_wit_1 : build_initial_frontier_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (start = n - L0 + 2) by lia.
  Exists slots vals starts los his bests.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures; dump_pre_spatial; auto; try (timeout 2 lia).
    apply piano_initial_complete; try lia. subst start; assumption.
Qed.

Lemma proof_of_build_initial_frontier_partial_solve_wit_12_pure : build_initial_frontier_partial_solve_wit_12_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_build_initial_frontier_partial_solve_wit_13_pure : build_initial_frontier_partial_solve_wit_13_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Local Opaque IntArray.full IntArray.seg IntArray.undef_full IntArray.undef_seg.
