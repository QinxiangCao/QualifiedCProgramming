From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.edit_strings Require Import edit_strings_goal.
From SimpleC.EE.LLM_bench.Algorithms.edit_strings Require Import edit_strings_c_program.
#[local] Existing Instance edit_strings_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.edit_strings Require Import edit_strings_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.edit_strings.edit_strings_lib.
Local Open Scope sac.
Local Opaque IntArray.undef_full IntArray.undef_seg IntArray.full IntArray.seg.


Require Import AUXLib.MonotonicList.
Local Open Scope list_scope.
Ltac edit_cancel :=
  elim_emp; sepcon_right_assoc;
  repeat match goal with
  | |- ?P ** _ |-- _ => progress (cancel P)
  | |- ?P |-- ?P => cancel
  end;
  try cancel.

Ltac edit_split_pures :=
  repeat match goal with |- _ |-- ?A && ?B =>
    _assert_pure A; _assert_pure B; apply _derivable1_andp_intros end.
Ltac edit_observe :=
  repeat match goal with H : Forall (eq 0) ?xs |- _ |-- ?Q =>
    match Q with context [Znth ?i xs 0] => rewrite (edit_zero_read xs i H) end end;
  try match goal with Hlo : Forall (Z.le ?lo) ?xs, Hhi : Forall (Z.ge ?hi) ?xs |- _ |-- ?Q =>
    match Q with context [Znth ?i xs 0] =>
      let Hb := fresh "Hread_bounds" in
      pose proof (edit_bounded_read xs i lo hi Hlo Hhi ltac:(lia)) as Hb end end.

Lemma proof_of_max_edit_string_matches_safety_wit_15 : max_edit_string_matches_safety_wit_15.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_18 : max_edit_string_matches_safety_wit_18.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_29 : max_edit_string_matches_safety_wit_29.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_31 : max_edit_string_matches_safety_wit_31.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_42 : max_edit_string_matches_safety_wit_42.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_45 : max_edit_string_matches_safety_wit_45.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_56 : max_edit_string_matches_safety_wit_56.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_58 : max_edit_string_matches_safety_wit_58.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_70 : max_edit_string_matches_safety_wit_70.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_72 : max_edit_string_matches_safety_wit_72.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_82 : max_edit_string_matches_safety_wit_82.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_84 : max_edit_string_matches_safety_wit_84.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_86 : max_edit_string_matches_safety_wit_86.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_88 : max_edit_string_matches_safety_wit_88.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_98 : max_edit_string_matches_safety_wit_98.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_100 : max_edit_string_matches_safety_wit_100.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_102 : max_edit_string_matches_safety_wit_102.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_104 : max_edit_string_matches_safety_wit_104.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_106 : max_edit_string_matches_safety_wit_106.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_108 : max_edit_string_matches_safety_wit_108.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_110 : max_edit_string_matches_safety_wit_110.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_safety_wit_112 : max_edit_string_matches_safety_wit_112.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  edit_observe.
  edit_split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_1_split_goal_1 : max_edit_string_matches_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: constructor.
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_1_split_goal_2 : max_edit_string_matches_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: constructor.
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_1_split_goal_3 : max_edit_string_matches_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: constructor.
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_1_split_goal_4 : max_edit_string_matches_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: constructor.
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_1_split_goal_spatial : max_edit_string_matches_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  remember 100000 as capacity eqn:Hcapacity.
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("seg1")) n capacity ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("seg2")) n capacity ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("cnt10")) n capacity ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("cnt11")) n capacity ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("cnt20")) n capacity ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("cnt21")) n capacity ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&("seg1")) 0 n).
  sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&("seg2")) 0 n).
  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  repeat cancel.
Qed.









Lemma proof_of_max_edit_string_matches_entail_wit_1 : max_edit_string_matches_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_1_split_goal_4.
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_2_split_goal_1 : max_edit_string_matches_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Forall_app. split; [assumption|repeat constructor].
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_2_split_goal_2 : max_edit_string_matches_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Forall_app. split; [assumption|repeat constructor].
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_2_split_goal_3 : max_edit_string_matches_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Forall_app. split; [assumption|repeat constructor].
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_2_split_goal_4 : max_edit_string_matches_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Forall_app. split; [assumption|repeat constructor].
Qed.

Lemma proof_of_max_edit_string_matches_entail_wit_2 : max_edit_string_matches_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_max_edit_string_matches_entail_wit_2_split_goal_4.
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_3_1 : max_edit_string_matches_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt10")) i (replace_Znth (0) (((Znth (0 - 0 ) c10 0) + 1 )) (c10))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("cnt11")) 0 i c11). Intros_p Harray_length_5.
  prop_apply (IntArray.seg_Zlength (&("cnt20")) 0 i c20). Intros_p Harray_length_6.
  prop_apply (IntArray.seg_Zlength (&("cnt21")) 0 i c21). Intros_p Harray_length_7.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hi_end : i = n) by lia. rewrite Hi_end in *. clear i Hi_end.
  assert (Hbuild : EditBuildMeaning s1_l t1_l n 1 [0] (replace_Znth 0 (Znth 0 c10 0 + 1) c10) c11).
  { eapply edit_build_first_zero; eauto; lia. }
  pose proof (edit_counts_bounds s1_l t1_l n 1 (replace_Znth 0 (Znth 0 c10 0 + 1) c10) c11
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) (proj2 Hbuild)) as [[Hzlo Hzhi] [Holo Hohi]].
  pose proof (edit_zero_bounds c20 n ltac:(lia) ltac:(eassumption)) as [H20lo H20hi].
  pose proof (edit_zero_bounds c21 n ltac:(lia) ltac:(eassumption)) as [H21lo H21hi].
  Exists [0] (replace_Znth 0 (Znth 0 c10 0 + 1) c10) c11 c20 c21.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single (&("seg1")) 0 0).
    replace (0 + 1) with 1 by lia.
    sep_apply (IntArray.seg_to_full (&("cnt11")) 0 n c11).
    replace ((&("cnt11")) + 0 * sizeof(INT)) with (&("cnt11")) by lia.
    sep_apply (IntArray.seg_to_full (&("cnt20")) 0 n c20).
    replace ((&("cnt20")) + 0 * sizeof(INT)) with (&("cnt20")) by lia.
    sep_apply (IntArray.seg_to_full (&("cnt21")) 0 n c21).
    replace ((&("cnt21")) + 0 * sizeof(INT)) with (&("cnt21")) by lia.
    replace (n - 0) with n by lia.
    edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; lia.

Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_3_2 : max_edit_string_matches_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt11")) i (replace_Znth (0) (((Znth (0 - 0 ) c11 0) + 1 )) (c11))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("cnt10")) 0 i c10). Intros_p Harray_length_5.
  prop_apply (IntArray.seg_Zlength (&("cnt20")) 0 i c20). Intros_p Harray_length_6.
  prop_apply (IntArray.seg_Zlength (&("cnt21")) 0 i c21). Intros_p Harray_length_7.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hi_end : i = n) by lia. rewrite Hi_end in *. clear i Hi_end.
  assert (Hbuild : EditBuildMeaning s1_l t1_l n 1 [0] c10 (replace_Znth 0 (Znth 0 c11 0 + 1) c11)).
  { eapply edit_build_first_one; eauto; lia. }
  pose proof (edit_counts_bounds s1_l t1_l n 1 c10 (replace_Znth 0 (Znth 0 c11 0 + 1) c11)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) (proj2 Hbuild)) as [[Hzlo Hzhi] [Holo Hohi]].
  pose proof (edit_zero_bounds c20 n ltac:(lia) ltac:(eassumption)) as [H20lo H20hi].
  pose proof (edit_zero_bounds c21 n ltac:(lia) ltac:(eassumption)) as [H21lo H21hi].
  Exists [0] c10 (replace_Znth 0 (Znth 0 c11 0 + 1) c11) c20 c21.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single (&("seg1")) 0 0).
    replace (0 + 1) with 1 by lia.
    sep_apply (IntArray.seg_to_full (&("cnt10")) 0 n c10).
    replace ((&("cnt10")) + 0 * sizeof(INT)) with (&("cnt10")) by lia.
    sep_apply (IntArray.seg_to_full (&("cnt20")) 0 n c20).
    replace ((&("cnt20")) + 0 * sizeof(INT)) with (&("cnt20")) by lia.
    sep_apply (IntArray.seg_to_full (&("cnt21")) 0 n c21).
    replace ((&("cnt21")) + 0 * sizeof(INT)) with (&("cnt21")) by lia.
    replace (n - 0) with n by lia.
    edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; lia.

Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_4_1 : max_edit_string_matches_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 (i + 1 ) (app (sg1) ((cons ((Znth ((i - 1 ) - 0 ) sg1 0)) ((@nil Z)))))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  match goal with H : EditBuildMeaning s1_l t1_l n i sg1 c10 c11 |- _ =>
    pose proof (proj1 H) as Hsegments; pose proof (proj2 H) as Hcounts end.
  assert (Hnewseg : EditSegmentMeaning t1_l (i + 1) (sg1 ++ [Znth (i - 1) sg1 0])).
  { apply edit_segment_extend_same; try assumption; try lia.
    unfold edit_edge_open; split; assumption. }
  pose proof (edit_segment_bound t1_l (sg1 ++ [Znth (i - 1) sg1 0]) (i + 1) i Hnewseg ltac:(lia)) as Hblock_bounds.
  Exists (sg1 ++ [Znth (i - 1) sg1 0]) c10 c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_4_2 : max_edit_string_matches_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 (i + 1 ) (app (sg1) ((cons (i) ((@nil Z)))))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  match goal with H : EditBuildMeaning s1_l t1_l n i sg1 c10 c11 |- _ =>
    pose proof (proj1 H) as Hsegments; pose proof (proj2 H) as Hcounts end.
  assert (Hnewseg : EditSegmentMeaning t1_l (i + 1) (sg1 ++ [i])).
  { apply edit_segment_extend_new; try assumption; try lia.
    unfold edit_edge_open; intros [Hleft Hright]; congruence. }
  pose proof (edit_segment_bound t1_l (sg1 ++ [i]) (i + 1) i Hnewseg ltac:(lia)) as Hblock_bounds.
  Exists (sg1 ++ [i]) c10 c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_4_3 : max_edit_string_matches_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 (i + 1 ) (app (sg1) ((cons (i) ((@nil Z)))))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  match goal with H : EditBuildMeaning s1_l t1_l n i sg1 c10 c11 |- _ =>
    pose proof (proj1 H) as Hsegments; pose proof (proj2 H) as Hcounts end.
  assert (Hnewseg : EditSegmentMeaning t1_l (i + 1) (sg1 ++ [i])).
  { apply edit_segment_extend_new; try assumption; try lia.
    unfold edit_edge_open; intros [Hleft Hright]; congruence. }
  pose proof (edit_segment_bound t1_l (sg1 ++ [i]) (i + 1) i Hnewseg ltac:(lia)) as Hblock_bounds.
  Exists (sg1 ++ [i]) c10 c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_5_1 : max_edit_string_matches_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt10")) n (replace_Znth (block1) (((Znth block1 c10 0) + 1 )) (c10))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 (i + 1 ) sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnewcounts : EditCountsMeaning s1_l t1_l n (i + 1) (replace_Znth block1 (Znth block1 c10 0 + 1) c10) c11).
  { eapply edit_counts_inc_zero; eauto; lia. }
  assert (Hnewbuild : EditBuildMeaning s1_l t1_l n (i + 1) sg1 (replace_Znth block1 (Znth block1 c10 0 + 1) c10) c11) by (split; assumption).
  pose proof (edit_counts_bounds s1_l t1_l n (i + 1) (replace_Znth block1 (Znth block1 c10 0 + 1) c10) c11
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) Hnewcounts) as [[Hzlo Hzhi] [Holo Hohi]].
  Exists sg1 (replace_Znth block1 (Znth block1 c10 0 + 1) c10) c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_5_2 : max_edit_string_matches_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt11")) n (replace_Znth (block1) (((Znth block1 c11 0) + 1 )) (c11))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 (i + 1 ) sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hbit : Znth i s1_l 0 = 1).
  { pose proof (edit_bounded_read s1_l i 0 1 ltac:(eassumption) ltac:(eassumption) ltac:(lia)); lia. }
  assert (Hnewcounts : EditCountsMeaning s1_l t1_l n (i + 1) c10 (replace_Znth block1 (Znth block1 c11 0 + 1) c11)).
  { eapply edit_counts_inc_one; eauto; lia. }
  assert (Hnewbuild : EditBuildMeaning s1_l t1_l n (i + 1) sg1 c10 (replace_Znth block1 (Znth block1 c11 0 + 1) c11)) by (split; assumption).
  pose proof (edit_counts_bounds s1_l t1_l n (i + 1) c10 (replace_Znth block1 (Znth block1 c11 0 + 1) c11)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) Hnewcounts) as [[Hzlo Hzhi] [Holo Hohi]].
  Exists sg1 c10 (replace_Znth block1 (Znth block1 c11 0 + 1) c11) c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_6_1 : max_edit_string_matches_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt20")) n (replace_Znth (0) (((Znth 0 c20 0) + 1 )) (c20))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 i sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hi_end : i = n) by lia. rewrite Hi_end in *. clear i Hi_end.
  assert (Hbuild : EditBuildMeaning s2_l t2_l n 1 [0] (replace_Znth 0 (Znth 0 c20 0 + 1) c20) c21).
  { eapply edit_build_first_zero; eauto; lia. }
  pose proof (edit_counts_bounds s2_l t2_l n 1 (replace_Znth 0 (Znth 0 c20 0 + 1) c20) c21
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) (proj2 Hbuild)) as [[Hzlo Hzhi] [Holo Hohi]].
  Exists sg1 [0] c10 c11 (replace_Znth 0 (Znth 0 c20 0 + 1) c20) c21.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single (&("seg2")) 0 0).
    replace (0 + 1) with 1 by lia.
    sep_apply (IntArray.seg_to_full (&("seg1")) 0 n sg1).
    replace ((&("seg1")) + 0 * sizeof(INT)) with (&("seg1")) by lia.
    replace (n - 0) with n by lia.
    edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; lia.

Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_6_2 : max_edit_string_matches_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt21")) n (replace_Znth (0) (((Znth 0 c21 0) + 1 )) (c21))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("seg1")) 0 i sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_8.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hi_end : i = n) by lia. rewrite Hi_end in *. clear i Hi_end.
  assert (Hbuild : EditBuildMeaning s2_l t2_l n 1 [0] c20 (replace_Znth 0 (Znth 0 c21 0 + 1) c21)).
  { eapply edit_build_first_one; eauto; lia. }
  pose proof (edit_counts_bounds s2_l t2_l n 1 c20 (replace_Znth 0 (Znth 0 c21 0 + 1) c21)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) (proj2 Hbuild)) as [[Hzlo Hzhi] [Holo Hohi]].
  Exists sg1 [0] c10 c11 c20 (replace_Znth 0 (Znth 0 c21 0 + 1) c21).
  split_pure_spatial.
  - sep_apply (IntArray.seg_single (&("seg2")) 0 0).
    replace (0 + 1) with 1 by lia.
    sep_apply (IntArray.seg_to_full (&("seg1")) 0 n sg1).
    replace ((&("seg1")) + 0 * sizeof(INT)) with (&("seg1")) by lia.
    replace (n - 0) with n by lia.
    edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; lia.

Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_7_1 : max_edit_string_matches_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.seg_Zlength (&("seg2")) 0 (i + 1 ) (app (sg2) ((cons ((Znth ((i - 1 ) - 0 ) sg2 0)) ((@nil Z)))))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  match goal with H : EditBuildMeaning s2_l t2_l n i sg2 c20 c21 |- _ =>
    pose proof (proj1 H) as Hsegments; pose proof (proj2 H) as Hcounts end.
  assert (Hnewseg : EditSegmentMeaning t2_l (i + 1) (sg2 ++ [Znth (i - 1) sg2 0])).
  { apply edit_segment_extend_same; try assumption; try lia.
    unfold edit_edge_open; split; assumption. }
  pose proof (edit_segment_bound t2_l (sg2 ++ [Znth (i - 1) sg2 0]) (i + 1) i Hnewseg ltac:(lia)) as Hblock_bounds.
  Exists sg1 (sg2 ++ [Znth (i - 1) sg2 0]) c10 c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_7_2 : max_edit_string_matches_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.seg_Zlength (&("seg2")) 0 (i + 1 ) (app (sg2) ((cons (i) ((@nil Z)))))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  match goal with H : EditBuildMeaning s2_l t2_l n i sg2 c20 c21 |- _ =>
    pose proof (proj1 H) as Hsegments; pose proof (proj2 H) as Hcounts end.
  assert (Hnewseg : EditSegmentMeaning t2_l (i + 1) (sg2 ++ [i])).
  { apply edit_segment_extend_new; try assumption; try lia.
    unfold edit_edge_open; intros [Hleft Hright]; congruence. }
  pose proof (edit_segment_bound t2_l (sg2 ++ [i]) (i + 1) i Hnewseg ltac:(lia)) as Hblock_bounds.
  Exists sg1 (sg2 ++ [i]) c10 c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_7_3 : max_edit_string_matches_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.seg_Zlength (&("seg2")) 0 (i + 1 ) (app (sg2) ((cons (i) ((@nil Z)))))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  match goal with H : EditBuildMeaning s2_l t2_l n i sg2 c20 c21 |- _ =>
    pose proof (proj1 H) as Hsegments; pose proof (proj2 H) as Hcounts end.
  assert (Hnewseg : EditSegmentMeaning t2_l (i + 1) (sg2 ++ [i])).
  { apply edit_segment_extend_new; try assumption; try lia.
    unfold edit_edge_open; intros [Hleft Hright]; congruence. }
  pose proof (edit_segment_bound t2_l (sg2 ++ [i]) (i + 1) i Hnewseg ltac:(lia)) as Hblock_bounds.
  Exists sg1 (sg2 ++ [i]) c10 c11 c20 c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_8_1 : max_edit_string_matches_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt20")) n (replace_Znth (block2) (((Znth block2 c20 0) + 1 )) (c20))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.seg_Zlength (&("seg2")) 0 (i + 1 ) sg2). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnewcounts : EditCountsMeaning s2_l t2_l n (i + 1) (replace_Znth block2 (Znth block2 c20 0 + 1) c20) c21).
  { eapply edit_counts_inc_zero; eauto; lia. }
  assert (Hnewbuild : EditBuildMeaning s2_l t2_l n (i + 1) sg2 (replace_Znth block2 (Znth block2 c20 0 + 1) c20) c21) by (split; assumption).
  pose proof (edit_counts_bounds s2_l t2_l n (i + 1) (replace_Znth block2 (Znth block2 c20 0 + 1) c20) c21
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) Hnewcounts) as [[Hzlo Hzhi] [Holo Hohi]].
  Exists sg1 sg2 c10 c11 (replace_Znth block2 (Znth block2 c20 0 + 1) c20) c21.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_8_2 : max_edit_string_matches_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt21")) n (replace_Znth (block2) (((Znth block2 c21 0) + 1 )) (c21))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_5.
  prop_apply (IntArray.seg_Zlength (&("seg2")) 0 (i + 1 ) sg2). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hbit : Znth i s2_l 0 = 1).
  { pose proof (edit_bounded_read s2_l i 0 1 ltac:(eassumption) ltac:(eassumption) ltac:(lia)); lia. }
  assert (Hnewcounts : EditCountsMeaning s2_l t2_l n (i + 1) c20 (replace_Znth block2 (Znth block2 c21 0 + 1) c21)).
  { eapply edit_counts_inc_one; eauto; lia. }
  assert (Hnewbuild : EditBuildMeaning s2_l t2_l n (i + 1) sg2 c20 (replace_Znth block2 (Znth block2 c21 0 + 1) c21)) by (split; assumption).
  pose proof (edit_counts_bounds s2_l t2_l n (i + 1) c20 (replace_Znth block2 (Znth block2 c21 0 + 1) c21)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) Hnewcounts) as [[Hzlo Hzhi] [Holo Hohi]].
  Exists sg1 sg2 c10 c11 c20 (replace_Znth block2 (Znth block2 c21 0 + 1) c21).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_9 : max_edit_string_matches_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_4.
  prop_apply (IntArray.seg_Zlength (&("seg2")) 0 i sg2). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hi_end : i = n) by lia. rewrite Hi_end in *. clear i Hi_end.
  assert (Hbinary1 : Forall (fun bit => bit = 0 \/ bit = 1) s1_l).
  { apply (proj2 (Forall_Znth _ 0 s1_l)); intros idx Hidx.
    pose proof (edit_bounded_read s1_l idx 0 1 ltac:(eassumption) ltac:(eassumption) ltac:(lia)); lia. }
  assert (Hbinary2 : Forall (fun bit => bit = 0 \/ bit = 1) s2_l).
  { apply (proj2 (Forall_Znth _ 0 s2_l)); intros idx Hidx.
    pose proof (edit_bounded_read s2_l idx 0 1 ltac:(eassumption) ltac:(eassumption) ltac:(lia)); lia. }
  destruct (edit_initial_remaining s1_l s2_l t1_l t2_l sg1 sg2 c10 c11 c20 c21 n
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    Hbinary1 Hbinary2 ltac:(eassumption) ltac:(eassumption)) as [rest [Hremaining Hanswer]].
  match goal with H : EditBuildMeaning s1_l t1_l n n sg1 c10 c11 |- _ =>
    pose proof (proj1 H) as Hsg1 end.
  match goal with H : EditBuildMeaning s2_l t2_l n n sg2 c20 c21 |- _ =>
    pose proof (proj1 H) as Hsg2 end.
  Exists sg1 sg2 c10 c11 c20 c21 rest (@nil Z) (@nil Z).
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full (&("seg2")) 0 n sg2).
    replace ((&("seg2")) + 0 * sizeof(INT)) with (&("seg2")) by lia.
    replace (n - 0) with n by lia.
    edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try reflexivity; lia.

Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_10 : max_edit_string_matches_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (edit_segment_bound t1_l sg1 n i ltac:(eassumption) ltac:(lia)) as Hsg1.
  pose proof (edit_segment_bound t2_l sg2 n i ltac:(eassumption) ltac:(lia)) as Hsg2.
  Exists sg1 sg2 c10 c11 c20 c21 rest prefix1 prefix2.
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_1 : max_edit_string_matches_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt20")) n (replace_Znth (b) (((Znth b c20 0) - 1 )) (c20))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n (replace_Znth (a) (((Znth a c10 0) - 1 )) (c10))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [0]) (prefix2 ++ [0]) (i + 1) (replace_Znth a (Znth a c10 0 - 1) c10) c11 (replace_Znth b (Znth b c20 0 - 1) c20) c21 (rest - 1)).
  { eapply edit_remaining_common_step with (n := n) (a := a) (b := b) (bit := 0); eauto; cbn [Z.eqb Pos.eqb]; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [0]) (prefix2 ++ [0]) (i + 1) (replace_Znth a (Znth a c10 0 - 1) c10) c11 (replace_Znth b (Znth b c20 0 - 1) c20) c21 n (rest - 1)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [0]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [0]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : (ans + 1) = EditPairMatches (prefix1 ++ [0]) (prefix2 ++ [0])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [0] [0]) with 1.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) ((ans + 1) + (rest - 1))).
  { replace ((ans + 1) + (rest - 1)) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 (replace_Znth a (Znth a c10 0 - 1) c10) c11 (replace_Znth b (Znth b c20 0 - 1) c20) c21 (rest - 1) (prefix1 ++ [0]) (prefix2 ++ [0]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_2 : max_edit_string_matches_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt21")) n (replace_Znth (b) (((Znth b c21 0) - 1 )) (c21))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n (replace_Znth (a) (((Znth a c11 0) - 1 )) (c11))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [1]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) c20 (replace_Znth b (Znth b c21 0 - 1) c21) (rest - 1)).
  { eapply edit_remaining_common_step with (n := n) (a := a) (b := b) (bit := 1); eauto; cbn [Z.eqb Pos.eqb]; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [1]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) c20 (replace_Znth b (Znth b c21 0 - 1) c21) n (rest - 1)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : (ans + 1) = EditPairMatches (prefix1 ++ [1]) (prefix2 ++ [1])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [1] [1]) with 1.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) ((ans + 1) + (rest - 1))).
  { replace ((ans + 1) + (rest - 1)) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 c10 (replace_Znth a (Znth a c11 0 - 1) c11) c20 (replace_Znth b (Znth b c21 0 - 1) c21) (rest - 1) (prefix1 ++ [1]) (prefix2 ++ [1]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_3 : max_edit_string_matches_entail_wit_11_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt21")) n (replace_Znth (b) (((Znth b c21 0) - 1 )) (c21))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n (replace_Znth (a) (((Znth a c11 0) - 1 )) (c11))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [1]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) c20 (replace_Znth b (Znth b c21 0 - 1) c21) (rest - 1)).
  { eapply edit_remaining_common_step with (n := n) (a := a) (b := b) (bit := 1); eauto; cbn [Z.eqb Pos.eqb]; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [1]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) c20 (replace_Znth b (Znth b c21 0 - 1) c21) n (rest - 1)
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : (ans + 1) = EditPairMatches (prefix1 ++ [1]) (prefix2 ++ [1])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [1] [1]) with 1.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) ((ans + 1) + (rest - 1))).
  { replace ((ans + 1) + (rest - 1)) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 c10 (replace_Znth a (Znth a c11 0 - 1) c11) c20 (replace_Znth b (Znth b c21 0 - 1) c21) (rest - 1) (prefix1 ++ [1]) (prefix2 ++ [1]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_4 : max_edit_string_matches_entail_wit_11_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt21")) n (replace_Znth (b) (((Znth b c21 0) - 1 )) (c21))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n (replace_Znth (a) (((Znth a c10 0) - 1 )) (c10))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [0]) (prefix2 ++ [1]) (i + 1) (replace_Znth a (Znth a c10 0 - 1) c10) c11 c20 (replace_Znth b (Znth b c21 0 - 1) c21) rest).
  { eapply edit_remaining_zero_one_step with (n := n); eauto; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [0]) (prefix2 ++ [1]) (i + 1) (replace_Znth a (Znth a c10 0 - 1) c10) c11 c20 (replace_Znth b (Znth b c21 0 - 1) c21) n rest
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [0]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : ans = EditPairMatches (prefix1 ++ [0]) (prefix2 ++ [1])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [0] [1]) with 0.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) (ans + rest)).
  { replace (ans + rest) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 (replace_Znth a (Znth a c10 0 - 1) c10) c11 c20 (replace_Znth b (Znth b c21 0 - 1) c21) rest (prefix1 ++ [0]) (prefix2 ++ [1]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_5 : max_edit_string_matches_entail_wit_11_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt21")) n (replace_Znth (b) (((Znth b c21 0) - 1 )) (c21))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n (replace_Znth (a) (((Znth a c10 0) - 1 )) (c10))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [0]) (prefix2 ++ [1]) (i + 1) (replace_Znth a (Znth a c10 0 - 1) c10) c11 c20 (replace_Znth b (Znth b c21 0 - 1) c21) rest).
  { eapply edit_remaining_zero_one_step with (n := n); eauto; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [0]) (prefix2 ++ [1]) (i + 1) (replace_Znth a (Znth a c10 0 - 1) c10) c11 c20 (replace_Znth b (Znth b c21 0 - 1) c21) n rest
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [0]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : ans = EditPairMatches (prefix1 ++ [0]) (prefix2 ++ [1])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [0] [1]) with 0.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) (ans + rest)).
  { replace (ans + rest) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 (replace_Znth a (Znth a c10 0 - 1) c10) c11 c20 (replace_Znth b (Znth b c21 0 - 1) c21) rest (prefix1 ++ [0]) (prefix2 ++ [1]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_6 : max_edit_string_matches_entail_wit_11_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt20")) n (replace_Znth (b) (((Znth b c20 0) - 1 )) (c20))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n (replace_Znth (a) (((Znth a c11 0) - 1 )) (c11))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [0]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) (replace_Znth b (Znth b c20 0 - 1) c20) c21 rest).
  { eapply edit_remaining_one_zero_step with (n := n); eauto; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [0]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) (replace_Znth b (Znth b c20 0 - 1) c20) c21 n rest
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [0]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : ans = EditPairMatches (prefix1 ++ [1]) (prefix2 ++ [0])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [1] [0]) with 0.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) (ans + rest)).
  { replace (ans + rest) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 c10 (replace_Znth a (Znth a c11 0 - 1) c11) (replace_Znth b (Znth b c20 0 - 1) c20) c21 rest (prefix1 ++ [1]) (prefix2 ++ [0]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_11_7 : max_edit_string_matches_entail_wit_11_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength (&("cnt20")) n (replace_Znth (b) (((Znth b c20 0) - 1 )) (c20))). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n (replace_Znth (a) (((Znth a c11 0) - 1 )) (c11))). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hnext : EditRemainingMatches s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [0]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) (replace_Znth b (Znth b c20 0 - 1) c20) c21 rest).
  { eapply edit_remaining_one_zero_step with (n := n); eauto; lia. }
  pose proof (edit_remaining_count_bounds s1_l s2_l t1_l t2_l sg1 sg2 (prefix1 ++ [1]) (prefix2 ++ [0]) (i + 1) c10 (replace_Znth a (Znth a c11 0 - 1) c11) (replace_Znth b (Znth b c20 0 - 1) c20) c21 n rest
    ltac:(lia) ltac:(lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia)
    ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(rewrite ?Zlength_replace_Znth; lia) ltac:(lia) Hnext)
    as [[H10lo H10hi] [[H11lo H11hi] [[H20lo H20hi] [H21lo H21hi]]]].
  assert (Hprefix1 : Zlength (prefix1 ++ [1]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix2 : Zlength (prefix2 ++ [0]) = i + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Hprefix_score : ans = EditPairMatches (prefix1 ++ [1]) (prefix2 ++ [0])).
  { rewrite edit_pair_app by lia. change (EditPairMatches [1] [0]) with 0.
    match goal with H : ans = EditPairMatches prefix1 prefix2 |- _ => rewrite <- H end; lia. }
  assert (Hanswer : EditStringsAnswer (map (Z.add 48) s1_l) (map (Z.add 48) s2_l)
    (map (Z.add 48) t1_l) (map (Z.add 48) t2_l) (ans + rest)).
  { replace (ans + rest) with (ans + rest) by lia. assumption. }
  Exists sg1 sg2 c10 (replace_Znth a (Znth a c11 0 - 1) c11) (replace_Znth b (Znth b c20 0 - 1) c20) c21 rest (prefix1 ++ [1]) (prefix2 ++ [0]).
  split_pure_spatial.
  - edit_cancel.
  - edit_split_pures; dump_pre_spatial; try assumption; try congruence; try (timeout 2 lia).
Qed. 

Lemma proof_of_max_edit_string_matches_entail_wit_12 : max_edit_string_matches_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength s1 n s1_l). Intros_p Harray_length_0.
  prop_apply (IntArray.full_Zlength s2 n s2_l). Intros_p Harray_length_1.
  prop_apply (IntArray.full_Zlength t1 n t1_l). Intros_p Harray_length_2.
  prop_apply (IntArray.full_Zlength t2 n t2_l). Intros_p Harray_length_3.
  prop_apply (IntArray.full_Zlength (&("seg1")) n sg1). Intros_p Harray_length_4.
  prop_apply (IntArray.full_Zlength (&("seg2")) n sg2). Intros_p Harray_length_5.
  prop_apply (IntArray.full_Zlength (&("cnt10")) n c10). Intros_p Harray_length_6.
  prop_apply (IntArray.full_Zlength (&("cnt11")) n c11). Intros_p Harray_length_7.
  prop_apply (IntArray.full_Zlength (&("cnt20")) n c20). Intros_p Harray_length_8.
  prop_apply (IntArray.full_Zlength (&("cnt21")) n c21). Intros_p Harray_length_9.
  repeat rewrite Zlength_replace_Znth in *;
  repeat rewrite Zlength_app in *;
  repeat rewrite Zlength_cons in *;
  repeat rewrite Zlength_nil in *;
  repeat rewrite Z.sub_0_r in *.
  assert (Hi_end : i = n) by lia. rewrite Hi_end in *. clear i Hi_end.
  pose proof (edit_remaining_empty s1_l s2_l t1_l t2_l sg1 sg2 prefix1 prefix2
    c10 c11 c20 c21 n rest ltac:(lia) ltac:(lia) ltac:(eassumption)) as Hzero.
  subst rest. rewrite Z.add_0_r in *.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("seg1")) n sg1).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("seg1")) n).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("seg1")) 0 n 100000 ltac:(lia)).
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("seg2")) n sg2).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("seg2")) n).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("seg2")) 0 n 100000 ltac:(lia)).
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("cnt10")) n c10).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("cnt10")) n).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("cnt10")) 0 n 100000 ltac:(lia)).
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("cnt11")) n c11).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("cnt11")) n).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("cnt11")) 0 n 100000 ltac:(lia)).
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("cnt20")) n c20).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("cnt20")) n).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("cnt20")) 0 n 100000 ltac:(lia)).
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("cnt21")) n c21).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("cnt21")) n).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("cnt21")) 0 n 100000 ltac:(lia)).
  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  remember 100000 as scratch_capacity eqn:Hscratch_capacity.
  apply _derivable1_andp_intros.
  - dump_pre_spatial; assumption.
  - cancel (IntArray.undef_full (&("seg1")) scratch_capacity).
    cancel (IntArray.undef_full (&("seg2")) scratch_capacity).
    cancel (IntArray.undef_full (&("cnt10")) scratch_capacity).
    cancel (IntArray.undef_full (&("cnt11")) scratch_capacity).
    cancel (IntArray.undef_full (&("cnt20")) scratch_capacity).
    cancel (IntArray.undef_full (&("cnt21")) scratch_capacity).
    cancel (IntArray.full s1 n s1_l).
    cancel (IntArray.full s2 n s2_l).
    cancel (IntArray.full t1 n t1_l).
    all: cancel.
Qed.
