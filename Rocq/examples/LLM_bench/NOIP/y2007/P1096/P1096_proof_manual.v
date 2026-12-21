From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1096 Require Import P1096_goal.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1096 Require Import P1096_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1096.P1096_lib.
Local Open Scope sac.

Lemma proof_of_count_double_hanoi_moves_safety_wit_10_split_goal_1 : count_double_hanoi_moves_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 61 data).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hin : In (Znth position data 0) data).
  { unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hlength. lia. }
  apply Forall_forall with (x := Znth position data 0) in PreH11; [|exact Hin].
  apply Forall_forall with (x := Znth position data 0) in PreH12; [|exact Hin].
  apply Z.gt_lt in PreH12.
  first [change (2 * Znth position data 0 + carry <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0 + carry)
        | change (2 * Znth position data 0 <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0)].
  lia.
Qed.

Lemma proof_of_count_double_hanoi_moves_safety_wit_10_split_goal_2 : count_double_hanoi_moves_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 61 data).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hin : In (Znth position data 0) data).
  { unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hlength. lia. }
  apply Forall_forall with (x := Znth position data 0) in PreH11; [|exact Hin].
  apply Forall_forall with (x := Znth position data 0) in PreH12; [|exact Hin].
  apply Z.gt_lt in PreH12.
  first [change (2 * Znth position data 0 + carry <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0 + carry)
        | change (2 * Znth position data 0 <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0)].
  lia.
Qed.

Lemma proof_of_count_double_hanoi_moves_safety_wit_10 : count_double_hanoi_moves_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_double_hanoi_moves_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_count_double_hanoi_moves_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_count_double_hanoi_moves_safety_wit_11_split_goal_1 : count_double_hanoi_moves_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 61 data).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hin : In (Znth position data 0) data).
  { unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hlength. lia. }
  apply Forall_forall with (x := Znth position data 0) in PreH11; [|exact Hin].
  apply Forall_forall with (x := Znth position data 0) in PreH12; [|exact Hin].
  apply Z.gt_lt in PreH12.
  first [change (2 * Znth position data 0 + carry <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0 + carry)
        | change (2 * Znth position data 0 <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0)].
  lia.
Qed.

Lemma proof_of_count_double_hanoi_moves_safety_wit_11_split_goal_2 : count_double_hanoi_moves_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 61 data).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hin : In (Znth position data 0) data).
  { unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hlength. lia. }
  apply Forall_forall with (x := Znth position data 0) in PreH11; [|exact Hin].
  apply Forall_forall with (x := Znth position data 0) in PreH12; [|exact Hin].
  apply Z.gt_lt in PreH12.
  first [change (2 * Znth position data 0 + carry <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0 + carry)
        | change (2 * Znth position data 0 <= 2147483647)
        | change (-2147483648 <= 2 * Znth position data 0)].
  lia.
Qed.

Lemma proof_of_count_double_hanoi_moves_safety_wit_11 : count_double_hanoi_moves_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_double_hanoi_moves_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_count_double_hanoi_moves_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_1_split_goal_1 : count_double_hanoi_moves_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(constructor).
  all: constructor.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_1_split_goal_2 : count_double_hanoi_moves_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(constructor).
  all: constructor.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_1_split_goal_3 : count_double_hanoi_moves_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(reflexivity).
  all: reflexivity.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_1 : count_double_hanoi_moves_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_double_hanoi_moves_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_count_double_hanoi_moves_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_count_double_hanoi_moves_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_2_split_goal_1 : count_double_hanoi_moves_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply Forall_app. split; [assumption|].
  constructor; [lia|constructor].
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_2_split_goal_2 : count_double_hanoi_moves_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply Forall_app. split; [assumption|].
  constructor; [lia|constructor].
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_2_split_goal_3 : count_double_hanoi_moves_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Happend : forall digits, HanoiDecimalValue (digits ++ 0 :: nil) = HanoiDecimalValue digits).
  { induction digits as [|digit rest IH]; [reflexivity|].
    change (digit + 10 * HanoiDecimalValue (rest ++ 0 :: nil) =
            digit + 10 * HanoiDecimalValue rest).
    now rewrite IH. }
  rewrite Happend. assumption.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_2 : count_double_hanoi_moves_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_double_hanoi_moves_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_count_double_hanoi_moves_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_count_double_hanoi_moves_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_3_split_goal_1 : count_double_hanoi_moves_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
  all: reflexivity.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_3 : count_double_hanoi_moves_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_double_hanoi_moves_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_4_split_goal_1 : count_double_hanoi_moves_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite decimal_prefix__decimal_carry by
    (try assumption; pose proof (hanoi_capacity__decimal_carry (level + 1) ltac:(lia)); lia).
  replace (level + 2) with (Z.succ (level + 1)) by lia.
  rewrite Z.pow_succ_r by lia.
  change (10 ^ 0) with 1.
  lia.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_4 : count_double_hanoi_moves_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_double_hanoi_moves_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_5 : count_double_hanoi_moves_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (total := 2 * Znth position data 0 + carry).
  set (updated := replace_Znth position (Z.rem total 10) data).
  prop_apply_p (IntArray.full_Zlength digits 61 updated).
  Intros_p Hlen.
  assert (Holdlen : Zlength data = 61).
  { unfold updated in Hlen. rewrite Zlength_replace_Znth in Hlen. exact Hlen. }
  pose proof (decimal_update__decimal_carry data position carry Holdlen
    ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption))
    as (Hquot & Hnonnegative & Hsmall & Hvalue).
  Exists updated.
  split_pure_spatial.
  - cancel (IntArray.full digits 61 updated).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + exact (proj1 Hquot).
    + exact (proj2 Hquot).
    + etransitivity; [exact Hvalue | exact PreH10].
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_6_split_goal_1 : count_double_hanoi_moves_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (position = 61) by lia.
  subst position.
  change (sublist 61 61 data) with (skipn 61 (firstn 61 data)) in PreH10.
  rewrite skipn_all2 in PreH10 by (rewrite length_firstn; lia).
  change (HanoiDecimalValue nil) with 0 in PreH10.
  pose proof (decimal_nonnegative__decimal_carry data PreH11).
  pose proof (hanoi_capacity__decimal_carry (level + 2) ltac:(lia)).
  assert (0 < 10 ^ 61) by (apply Z.pow_pos_nonneg; lia).
  replace (level + 1 + 1) with (level + 2) by lia.
  nia.
Qed.

Lemma proof_of_count_double_hanoi_moves_entail_wit_6 : count_double_hanoi_moves_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_double_hanoi_moves_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_count_double_hanoi_moves_return_wit_1_split_goal_1 : count_double_hanoi_moves_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hvalue : HanoiDecimalValue ?digits = 2 ^ (?level + 1) - 2
      |- MinimumDoubleHanoiMoves ?n ?digits =>
    replace n with level by lia;
    apply hanoi_minimum_decimal__hanoi_optimality; [lia | exact Hvalue]
  end.
Qed.

Lemma proof_of_count_double_hanoi_moves_return_wit_1 : count_double_hanoi_moves_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_double_hanoi_moves_return_wit_1_split_goal_1.
Qed.
