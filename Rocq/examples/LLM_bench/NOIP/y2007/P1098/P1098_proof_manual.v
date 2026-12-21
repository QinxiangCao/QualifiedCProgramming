From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1098 Require Import P1098_goal.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1098 Require Import P1098_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1098.P1098_lib.
Local Open Scope sac.

Lemma proof_of_is_expandable_range_return_wit_1_split_goal_1 : is_expandable_range_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeExpandable.
  rewrite Bool.andb_true_iff, Bool.orb_true_iff, !Bool.andb_true_iff,
    Z.ltb_lt, !Z.leb_le.
  intuition lia.
Qed.

Lemma proof_of_is_expandable_range_return_wit_1 : is_expandable_range_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_expandable_range_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_is_expandable_range_return_wit_2_split_goal_1 : is_expandable_range_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeExpandable.
  rewrite Bool.andb_true_iff, Bool.orb_true_iff, !Bool.andb_true_iff,
    Z.ltb_lt, !Z.leb_le.
  intuition lia.
Qed.

Lemma proof_of_is_expandable_range_return_wit_2 : is_expandable_range_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_expandable_range_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_is_expandable_range_return_wit_3_split_goal_1 : is_expandable_range_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeExpandable.
  rewrite Bool.andb_true_iff, Bool.orb_true_iff, !Bool.andb_true_iff,
    Z.ltb_lt, !Z.leb_le.
  intuition lia.
Qed.

Lemma proof_of_is_expandable_range_return_wit_3 : is_expandable_range_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_expandable_range_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_is_expandable_range_return_wit_4_split_goal_1 : is_expandable_range_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeExpandable.
  rewrite Bool.andb_true_iff, Bool.orb_true_iff, !Bool.andb_true_iff,
    Z.ltb_lt, !Z.leb_le.
  intuition lia.
Qed.

Lemma proof_of_is_expandable_range_return_wit_4 : is_expandable_range_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_expandable_range_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_is_expandable_range_return_wit_5_split_goal_1 : is_expandable_range_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeExpandable.
  rewrite Bool.andb_true_iff, Bool.orb_true_iff, !Bool.andb_true_iff,
    Z.ltb_lt, !Z.leb_le.
  intuition lia.
Qed.

Lemma proof_of_is_expandable_range_return_wit_5 : is_expandable_range_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_expandable_range_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_is_expandable_range_return_wit_6_split_goal_1 : is_expandable_range_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RangeExpandable.
  rewrite Bool.andb_true_iff, Bool.orb_true_iff, !Bool.andb_true_iff,
    Z.ltb_lt, !Z.leb_le.
  intuition lia.
Qed.

Lemma proof_of_is_expandable_range_return_wit_6 : is_expandable_range_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_expandable_range_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_render_range_character_return_wit_1_split_goal_1 : render_range_character_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold RenderRangeCharacter.
  all: repeat match goal with
  | |- context [Z.eqb ?left ?right] =>
      let H := fresh "Hstyle" in
      destruct (Z.eqb left right) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]
  | |- context [Z.leb ?left ?right] =>
      let H := fresh "Hcode" in
      destruct (Z.leb left right) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end.
  all: first [reflexivity | lia].
Qed.

Lemma proof_of_render_range_character_return_wit_1 : render_range_character_return_wit_1.
Proof.
aggressive_pre_process.
  Goal_apply proof_of_render_range_character_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_render_range_character_return_wit_2_split_goal_1 : render_range_character_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold RenderRangeCharacter.
  all: repeat match goal with
  | |- context [Z.eqb ?left ?right] =>
      let H := fresh "Hstyle" in
      destruct (Z.eqb left right) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]
  | |- context [Z.leb ?left ?right] =>
      let H := fresh "Hcode" in
      destruct (Z.leb left right) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end.
  all: first [reflexivity | lia].
Qed.

Lemma proof_of_render_range_character_return_wit_2 : render_range_character_return_wit_2.
Proof.
aggressive_pre_process.
  Goal_apply proof_of_render_range_character_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_render_range_character_return_wit_3_split_goal_1 : render_range_character_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold RenderRangeCharacter.
  all: repeat match goal with
  | |- context [Z.eqb ?left ?right] =>
      let H := fresh "Hstyle" in
      destruct (Z.eqb left right) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]
  | |- context [Z.leb ?left ?right] =>
      let H := fresh "Hcode" in
      destruct (Z.leb left right) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end.
  all: first [reflexivity | lia].
Qed.

Lemma proof_of_render_range_character_return_wit_3 : render_range_character_return_wit_3.
Proof.
aggressive_pre_process.
  Goal_apply proof_of_render_range_character_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_render_range_character_return_wit_4_split_goal_1 : render_range_character_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold RenderRangeCharacter.
  all: repeat match goal with
  | |- context [Z.eqb ?left ?right] =>
      let H := fresh "Hstyle" in
      destruct (Z.eqb left right) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]
  | |- context [Z.leb ?left ?right] =>
      let H := fresh "Hcode" in
      destruct (Z.leb left right) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end.
  all: first [reflexivity | lia].
Qed.

Lemma proof_of_render_range_character_return_wit_4 : render_range_character_return_wit_4.
Proof.
aggressive_pre_process.
  Goal_apply proof_of_render_range_character_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_1_split_goal_1 : append_expanded_range_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: cbn [RangeFillPrefix ZRange.Zrange ZRange.Zrange_aux flat_map].
  all: rewrite app_nil_r; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_1 : append_expanded_range_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_expanded_range_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_2_1_split_goal_1 : append_expanded_range_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: exact PreH1.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_2_1_split_goal_2 : append_expanded_range_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: cbn [RepeatASCII Z.to_nat repeat].
  all: rewrite app_nil_r; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_2_1 : append_expanded_range_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_expanded_range_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_append_expanded_range_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_2_2_split_goal_1 : append_expanded_range_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold RangeCode.
  all: rewrite (proj2 (Z.eqb_neq direction 2) PreH4); exact PreH1.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_2_2_split_goal_2 : append_expanded_range_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: cbn [RepeatASCII Z.to_nat repeat].
  all: rewrite app_nil_r; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_2_2 : append_expanded_range_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_expanded_range_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_append_expanded_range_entail_wit_2_2_split_goal_2.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_3_split_goal_1 : append_expanded_range_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold RepeatASCII.
  all: rewrite Z2Nat.inj_add by lia.
  all: rewrite repeat_app, <- app_assoc; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_3 : append_expanded_range_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_expanded_range_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_4_split_goal_1 : append_expanded_range_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace copy with repeats by lia; ring.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_4_split_goal_2 : append_expanded_range_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace copy with repeats by lia.
  all: rewrite range_fill_snoc__range_output by lia.
  all: rewrite PreH21, <- app_assoc; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_entail_wit_4 : append_expanded_range_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_expanded_range_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_append_expanded_range_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_append_expanded_range_return_wit_1_split_goal_1 : append_expanded_range_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace offset with (right - left - 1) by lia; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_return_wit_1_split_goal_2 : append_expanded_range_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace offset with (right - left - 1) by lia; reflexivity.
Qed.

Lemma proof_of_append_expanded_range_return_wit_1 : append_expanded_range_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_expanded_range_return_wit_1_split_goal_1.
  - Goal_apply proof_of_append_expanded_range_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_1_split_goal_1 : expand_abbreviated_string_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_1 : expand_abbreviated_string_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_1_split_goal_1 : expand_abbreviated_string_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite expansion_prefix_snoc__input_positions by lia.
  unfold ExpansionAt.
  unfold RangeExpandable in PreH2.
  apply Bool.not_true_is_false in PreH2.
  rewrite PreH5, (proj2 (Z.ltb_lt _ _) PreH4),
    (proj2 (Z.ltb_lt _ _) PreH3).
  simpl. rewrite PreH2. reflexivity.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_1 : expand_abbreviated_string_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_2_split_goal_1 : expand_abbreviated_string_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite expansion_prefix_snoc__input_positions by lia.
  unfold ExpansionAt.
  assert (Htest : Z.ltb 0 index = false) by (apply Z.ltb_ge; lia).
  rewrite PreH2, Htest. reflexivity.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_2 : expand_abbreviated_string_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_3_split_goal_1 : expand_abbreviated_string_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite expansion_prefix_snoc__input_positions by lia.
  unfold ExpansionAt.
  rewrite (proj2 (Z.eqb_neq _ _) PreH1). reflexivity.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_3 : expand_abbreviated_string_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_4_split_goal_1 : expand_abbreviated_string_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite expansion_prefix_snoc__input_positions by lia.
  unfold ExpansionAt.
  assert (Htest : Z.ltb (index + 1)%Z length = false) by (apply Z.ltb_ge; lia).
  rewrite PreH3, (proj2 (Z.ltb_lt _ _) PreH2), Htest. reflexivity.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_4 : expand_abbreviated_string_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_4_split_goal_1.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_5_split_goal_1 : expand_abbreviated_string_entail_wit_4_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_5_split_goal_2 : expand_abbreviated_string_entail_wit_4_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_5_split_goal_3 : expand_abbreviated_string_entail_wit_4_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite expansion_prefix_snoc__input_positions by lia.
  unfold ExpansionAt.
  unfold RangeExpandable in PreH3.
  rewrite PreH10, (proj2 (Z.ltb_lt _ _) PreH9),
    (proj2 (Z.ltb_lt _ _) PreH8).
  simpl. rewrite PreH3. reflexivity.
Qed.

Lemma proof_of_expand_abbreviated_string_entail_wit_4_5 : expand_abbreviated_string_entail_wit_4_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_5_split_goal_1.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_5_split_goal_2.
  - Goal_apply proof_of_expand_abbreviated_string_entail_wit_4_5_split_goal_3.
Qed.

Lemma proof_of_expand_abbreviated_string_return_wit_1_split_goal_1 : expand_abbreviated_string_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (replace index with length by lia; reflexivity).
Qed.

Lemma proof_of_expand_abbreviated_string_return_wit_1 : expand_abbreviated_string_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expand_abbreviated_string_return_wit_1_split_goal_1.
Qed.
