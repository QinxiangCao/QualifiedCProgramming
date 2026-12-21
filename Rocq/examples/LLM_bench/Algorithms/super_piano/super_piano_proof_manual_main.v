Require Import SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.
#[local] Existing Instance super_piano_c_program.ProgramCEnv | 0.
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




Lemma proof_of_superPiano_safety_wit_50 : superPiano_safety_wit_50.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hvalue_int : -2147483648 <= value <= 2147483647).
  {
    match goal with
    | Hvalid : ValidNodeFields ps n L0 R_2 value start lo hi best |- _ =>
        unfold ValidNodeFields in Hvalid; rewrite ValidNode_unfold in Hvalid; cbn in Hvalid;
        destruct Hvalid as [_ [_ [_ [_ [_ [_ [_ [_ [Hvalue _]]]]]]]]];
        rewrite Hvalue
    end.
    eapply PrefixSums_diff_int_bounds; eauto; lia.
  }
  pose proof
    (frontier_total_int64_bound
       l ps n L0 R_2 chosen t total (sublist 0 hsize pop_slots)
       PreH19 PreH18 PreH11 InputBounds PreH29) as Htotal_bound.
  piano_split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_superPiano_safety_wit_65 : superPiano_safety_wit_65.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat match goal with H : ?r = Znth _ _ _ |- _ => is_var r; subst r end.
  try piano_input_bounds.
  piano_normalize_nodes.
  match goal with |- _ |-- ?P => lazymatch P with context [Znth ?i ?ps 0 - Znth ?j ?ps 0] =>
    assert (Hdiff : -2147483648 <= Znth i ps 0 - Znth j ps 0 <= 2147483647) by
      (eapply PrefixSums_diff_int_bounds; eauto; lia)
  end end.
  piano_split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_superPiano_safety_wit_91 : superPiano_safety_wit_91.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat match goal with H : ?r = Znth _ _ _ |- _ => is_var r; subst r end.
  try piano_input_bounds.
  piano_normalize_nodes.
  match goal with |- _ |-- ?P => lazymatch P with context [Znth ?i ?ps 0 - Znth ?j ?ps 0] =>
    assert (Hdiff : -2147483648 <= Znth i ps 0 - Znth j ps 0 <= 2147483647) by
      (eapply PrefixSums_diff_int_bounds; eauto; lia)
  end end.
  piano_split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_superPiano_safety_wit_100 : superPiano_safety_wit_100.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat match goal with H : ?r = Znth _ _ _ |- _ => is_var r; subst r end.
  try piano_input_bounds.
  piano_normalize_nodes.
  match goal with |- _ |-- ?P => lazymatch P with context [Znth ?i ?ps 0 - Znth ?j ?ps 0] =>
    assert (Hdiff : -2147483648 <= Znth i ps 0 - Znth j ps 0 <= 2147483647) by
      (eapply PrefixSums_diff_int_bounds; eauto; lia)
  end end.
  piano_split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_superPiano_entail_wit_1 : superPiano_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists ps ans. split_pure_spatial.
  - assert (Hprefix_bound : 0 <= n + 1 <= 100001) by lia.
    assert (Hsparse_bound : 0 <= (n + 1) * 17 <= 1700017) by lia.
    assert (Hheap_bound : 0 <= n + k + 1 <= 200000) by lia.
    remember 100001 as prefix_capacity eqn:Hprefix_capacity in *.
    remember 1700017 as sparse_capacity eqn:Hsparse_capacity in *.
    remember 200000 as heap_capacity eqn:Hheap_capacity in *.
    clear Hprefix_capacity Hsparse_capacity Hheap_capacity.
    simpl.
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "prefix" )) (n+1) prefix_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "prefix" )) 0 (n+1)).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "st" )) ((n+1)*17) sparse_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "st" )) 0 ((n+1)*17)).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "heap_value" )) (n+k+1) heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "heap_value" )) 0 (n+k+1)).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "heap_start" )) (n+k+1) heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "heap_start" )) 0 (n+k+1)).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "heap_lo" )) (n+k+1) heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "heap_lo" )) 0 (n+k+1)).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "heap_hi" )) (n+k+1) heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "heap_hi" )) 0 (n+k+1)).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "heap_best" )) (n+k+1) heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "heap_best" )) 0 (n+k+1)).
    simpl. rewrite !Z.sub_0_r. piano_cancel.
  - LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_superPiano_entail_wit_2 : superPiano_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hps_eq : ps = ps_2).
  {
    eapply PrefixSums_functional; eauto.
  }
  subst ps.
  Exists ps_2 ans (zeros ((n + 1) * ST_LEVELS)).
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: try (dump_pre_spatial; try assumption; try (timeout 2 lia)).
    + rewrite Zlength_correct.
      unfold zeros.
      rewrite repeat_length.
      unfold ST_LEVELS.
      rewrite Z2Nat.id by lia.
      lia.
Qed.

Lemma proof_of_superPiano_entail_wit_3 : superPiano_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold InitialFrontierState in PreH5.
  Exists ps ans table slots vals starts los his bests (@nil Z).
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_superPiano_entail_wit_4 : superPiano_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hhsize_pos : 0 < hsize) by (apply PreH38; exact PreH16).
  assert (Hslots_len : hsize <= Zlength slots).
  { rewrite PreH29. exact PreH34. }
  pose proof
    (frontier_state_top_node_valid
      ps n L0 R_2 chosen t total slots hsize
      Hhsize_pos Hslots_len PreH36)
    as Htop_valid.
  assert (
    ValidNodeFields ps n L0 R_2
      (heap_top_value slots) (heap_top_start slots)
      (heap_top_lo slots) (heap_top_hi slots) (heap_top_best slots))
    by exact Htop_valid.
  assert (Hvalid_ret :
    ValidNodeFields ps n L0 R_2 retval retval_2 retval_3 retval_4 retval_5).
  {
    rewrite PreH10, PreH7, PreH4, PreH1, PreH13.
    exact Htop_valid.
  }
  pose proof Hvalid_ret as Hvalid_ret'.
  unfold ValidNodeFields in Hvalid_ret'; rewrite ValidNode_unfold in Hvalid_ret'; cbn in Hvalid_ret'.
  destruct Hvalid_ret' as
    [_ [Hret_start1 [Hret_startn [Hret_startlo [_ [Hret_hi [Hret_lo_best [Hret_best_hi _]]]]]]]].
  assert (Hret_hi_n : retval_4 <= n) by
    (eapply Z.le_trans; [exact Hret_hi | apply Z.le_min_l]).
  Exists ps ans st_slots slots vals starts los his bests chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_superPiano_entail_wit_5 : superPiano_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat match goal with H : ?r = Znth _ _ _ |- _ => is_var r; subst r end.
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists query_ps ans query_st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: try (dump_pre_spatial; try assumption; try (timeout 2 lia)).
    all: try (eapply frontier_pop_to_split_both_children; eauto; lia).
    all: try (eapply valid_node_fields_left_child; eauto; lia).
    all: try (eapply valid_node_fields_right_child; eauto; lia).
Qed.

Lemma proof_of_superPiano_entail_wit_6 : superPiano_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat match goal with H : ?r = Znth _ _ _ |- _ => is_var r; subst r end.
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists query_ps ans query_st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: try (dump_pre_spatial; try assumption; try (timeout 2 lia)).
    all: try (eapply frontier_pop_to_split_left_only; eauto; lia).
    all: try (eapply valid_node_fields_left_child; eauto; lia).
    all: try (eapply valid_node_fields_right_child; eauto; lia).
Qed.

Lemma proof_of_superPiano_entail_wit_7 : superPiano_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists query_ps ans query_st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: try (dump_pre_spatial; try assumption; try (timeout 2 lia)).
    all: try (eapply frontier_pop_to_split_singleton; eauto; lia).
Qed.

Lemma proof_of_superPiano_entail_wit_11 : superPiano_entail_wit_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists push_ps ans st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: dump_pre_spatial; try assumption; try (timeout 2 lia).
    + match goal with
      | Hpush : FrontierPushFields _ _ _ _ _ _ _ _ |- _ =>
          unfold FrontierPushFields in Hpush;
          eapply frontier_split_push_left_keeps_right_pending; eauto
      end.
Qed.

Lemma proof_of_superPiano_entail_wit_12 : superPiano_entail_wit_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat match goal with H : ?r = Znth _ _ _ |- _ => is_var r; subst r end.
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists query_ps ans query_st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: try (dump_pre_spatial; try assumption; try (timeout 2 lia)).
    all: try (eapply frontier_pop_to_split_right_only; eauto; lia).
    all: try (eapply valid_node_fields_left_child; eauto; lia).
    all: try (eapply valid_node_fields_right_child; eauto; lia).
Qed.

Lemma proof_of_superPiano_entail_wit_13_1 : superPiano_entail_wit_13_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  pose proof PreH26 as Hsplit_copy.
  assert (Hright_int : -2147483648 <= right_value <= 2147483647).
  {
    eapply (ValidNodeFields_value_int_bound l right_ps n L0 R_2
      right_value start (best + 1) hi right_best); eauto; lia.
  }
  assert (Hleft_int : -2147483648 <= left_value <= 2147483647).
  {
    eapply (ValidNodeFields_value_int_bound l right_ps n L0 R_2
      left_value start lo (best - 1) left_best); eauto; lia.
  }
  pose proof PreH51 as Hleft_fields.
  unfold ValidNodeFields in Hleft_fields; rewrite ValidNode_unfold in Hleft_fields; cbn in Hleft_fields.
  destruct Hleft_fields as [_ [_ [_ [Hleft_startlo _]]]].
  pose proof PreH52 as Hvalid.
  unfold ValidNodeFields in Hvalid; rewrite ValidNode_unfold in Hvalid; cbn in Hvalid.
  destruct Hvalid as [_ [_ [_ [Hstartlo [_ [Hhimin _]]]]]].
  Exists right_ps ans st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: dump_pre_spatial; try assumption; try (timeout 2 lia).
    + unfold FrontierPushFields in PreH4.
      eapply (frontier_split_push_single_pending_forms_frontier
        right_ps n L0 R_2
        (ChordCode n start best :: chosen)
        (t + 1) total right_slots hsize
        (mkNode right_value start (best + 1) hi right_best)
        slots_out).
      * exact PreH4.
      * exact Hsplit_copy.
Qed.

Lemma proof_of_superPiano_entail_wit_13_2 : superPiano_entail_wit_13_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hleft_int : -2147483648 <= left_value <= 2147483647).
  {
    rewrite PreH21; lia.
  }
  assert (Hright_int : -2147483648 <= right_value <= 2147483647).
  {
    eapply (ValidNodeFields_value_int_bound l right_ps n L0 R_2
      right_value start (best + 1) hi right_best); eauto; lia.
  }
  assert (Hstart_lo : start + L0 - 1 <= lo).
  {
    unfold ValidNodeFields in PreH45; rewrite ValidNode_unfold in PreH45; cbn in PreH45.
    lia.
  }
  pose proof PreH45 as Hvalid_fields.
  unfold ValidNodeFields in Hvalid_fields; rewrite ValidNode_unfold in Hvalid_fields; cbn in Hvalid_fields.
  destruct Hvalid_fields as
    [Hps_len [Hstart_ge [Hstart_le [Hstart_lo_field [Hlo_hi [Hhi_min
      [Hlo_best [Hbest_hi [Hvalue_field Hmax_field]]]]]]]]].
  Exists right_ps ans st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: dump_pre_spatial; try assumption; try (timeout 2 lia).
    + unfold FrontierPushFields in PreH4.
      eapply (frontier_split_push_single_pending_forms_frontier
        right_ps n L0 R_2
        (ChordCode n start best :: chosen)
        (t + 1) total right_slots hsize
        (mkNode right_value start (best + 1) hi right_best)
        slots_out).
      * exact PreH4.
      * exact PreH28.
Qed.

Lemma proof_of_superPiano_entail_wit_13_3 : superPiano_entail_wit_13_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hright_int : -2147483648 <= right_value <= 2147483647).
  {
    rewrite PreH20; lia.
  }
  assert (Hleft_int : -2147483648 <= left_value <= 2147483647).
  {
    rewrite PreH18; lia.
  }
  assert (Hstart_lo : start + L0 - 1 <= lo).
  {
    unfold ValidNodeFields in PreH34; rewrite ValidNode_unfold in PreH34; cbn in PreH34.
    lia.
  }
  pose proof PreH34 as Hvalid_fields.
  unfold ValidNodeFields in Hvalid_fields; rewrite ValidNode_unfold in Hvalid_fields; cbn in Hvalid_fields.
  destruct Hvalid_fields as
    [Hps_len [Hstart_ge [Hstart_le [Hstart_lo_field [Hlo_hi [Hhi_min
      [Hlo_best [Hbest_hi [Hvalue_field Hmax_field]]]]]]]]].
  Exists ps ans st_slots slots vals starts los his bests chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: dump_pre_spatial; try assumption; try (timeout 2 lia).
Qed.

Lemma proof_of_superPiano_entail_wit_13_4 : superPiano_entail_wit_13_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  assert (Hright_int : -2147483648 <= right_value <= 2147483647).
  {
    rewrite PreH46; lia.
  }
  assert (Hleft_int : -2147483648 <= left_value <= 2147483647).
  {
    eapply (ValidNodeFields_value_int_bound l push_ps n L0 R_2
      left_value start lo (best - 1) left_best); eauto; lia.
  }
  assert (Hstart_lo : start + L0 - 1 <= lo).
  {
    unfold ValidNodeFields in PreH47; rewrite ValidNode_unfold in PreH47; cbn in PreH47.
    lia.
  }
  pose proof PreH47 as Hvalid_fields.
  unfold ValidNodeFields in Hvalid_fields; rewrite ValidNode_unfold in Hvalid_fields; cbn in Hvalid_fields.
  destruct Hvalid_fields as
    [Hps_len [Hstart_ge [Hstart_le [Hstart_lo_field [Hlo_hi [Hhi_min
      [Hlo_best [Hbest_hi [Hvalue_field Hmax_field]]]]]]]]].
  Exists push_ps ans st_slots slots_out vals_out starts_out los_out his_out bests_out chosen.
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: dump_pre_spatial; try assumption; try (timeout 2 lia).
    + unfold FrontierPushFields in PreH5.
      eapply (frontier_split_push_single_pending_forms_frontier
        push_ps n L0 R_2
        (ChordCode n start best :: chosen)
        (t + 1) total push_slots hsize
        (mkNode left_value start lo (best - 1) left_best)
        slots_out).
      * exact PreH5.
      * exact PreH27.
Qed.

Lemma proof_of_superPiano_entail_wit_14 : superPiano_entail_wit_14.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists ps ans st_slots slots vals starts los his bests (ChordCode n start best :: chosen).
  split_pure_spatial.
  - piano_cancel.
  - piano_split_pures.
    all: dump_pre_spatial; try assumption; try (timeout 2 lia).
    + intros Hmore.
      assert (Hcap : hsize <= Zlength slots).
      { rewrite PreH13; lia. }
      exact (frontier_state_nonempty_if_more_choices_remain
        ps n L0 R_2 k ans
        (ChordCode n start best :: chosen) (t + 1) total slots hsize
        PreH12 PreH32 PreH29 Hcap Hmore).
Qed.

Lemma proof_of_superPiano_entail_wit_15 : superPiano_entail_wit_15.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists ps. split_pure_spatial.
  - assert (Hprefix_bound : 0 <= n + 1 <= 100001) by lia.
    assert (Hsparse_bound : 0 <= (n + 1) * 17 <= 1700017) by lia.
    assert (Hheap_bound : 0 <= n + k + 1 <= 200000) by lia.
    remember 100001 as prefix_capacity eqn:Hprefix_capacity in *.
    remember 1700017 as sparse_capacity eqn:Hsparse_capacity in *.
    remember 200000 as heap_capacity eqn:Hheap_capacity in *.
    clear Hprefix_capacity Hsparse_capacity Hheap_capacity.
    rewrite !Z.mul_0_l, !Z.add_0_r.
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "prefix" )) (n+1) ps).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "prefix" )) (n+1)).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "prefix" )) 0 (n+1) prefix_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "st" )) ((n+1)*17) st_slots).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "st" )) ((n+1)*17)).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "st" )) 0 ((n+1)*17) sparse_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "heap_value" )) heap_cap vals).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "heap_value" )) heap_cap).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "heap_value" )) 0 heap_cap heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "heap_start" )) heap_cap starts).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "heap_start" )) heap_cap).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "heap_start" )) 0 heap_cap heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "heap_lo" )) heap_cap los).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "heap_lo" )) heap_cap).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "heap_lo" )) 0 heap_cap heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "heap_hi" )) heap_cap his).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "heap_hi" )) heap_cap).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "heap_hi" )) 0 heap_cap heap_capacity ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_to_undef_full (&( "heap_best" )) heap_cap bests).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "heap_best" )) heap_cap).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&( "heap_best" )) 0 heap_cap heap_capacity ltac:(lia)).
    simpl. rewrite !Z.sub_0_r. piano_cancel.
  - piano_split_pures; dump_pre_spatial; try assumption; try lia.
    assert (t = k) by lia. subst t.
    eapply frontier_state_complete_implies_answer. eassumption.
Qed.

Lemma proof_of_superPiano_return_wit_1 : superPiano_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ps.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; assumption].
Qed.

Lemma proof_of_superPiano_partial_solve_wit_1_pure : superPiano_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
  try piano_input_bounds.
  piano_normalize_nodes.
  Exists ps.
  piano_split_pures.
  all: dump_pre_spatial; try assumption; try (timeout 2 lia).
Qed.

Lemma proof_of_superPiano_partial_solve_wit_3_pure : superPiano_partial_solve_wit_3_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  match goal with H : PrefixSums l ?ps |- _ =>
    pose proof (piano_prefix_bounds l ps n ltac:(eassumption) ltac:(eassumption)
      ltac:(lia) ltac:(eassumption) ltac:(eassumption)) as [Hpslo Hpshi];
    pose proof (proj1 H) as Hpslen
  end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence;
    try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_4_pure : superPiano_partial_solve_wit_4_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_5_pure : superPiano_partial_solve_wit_5_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_6_pure : superPiano_partial_solve_wit_6_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_7_pure : superPiano_partial_solve_wit_7_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_8_pure : superPiano_partial_solve_wit_8_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_9_pure : superPiano_partial_solve_wit_9_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_19_pure : superPiano_partial_solve_wit_19_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_20_pure : superPiano_partial_solve_wit_20_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_21_pure : superPiano_partial_solve_wit_21_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.

Lemma proof_of_superPiano_partial_solve_wit_22_pure : superPiano_partial_solve_wit_22_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  piano_normalize_nodes.
  try match goal with H : ?done < ?limit -> 0 < ?size |- _ =>
    assert (Hnonempty : 0 < size) by (apply H; lia) end.
  piano_split_pures; dump_pre_spatial; try assumption; try congruence; try (solve [etransitivity; eassumption]); lia.
Qed.
