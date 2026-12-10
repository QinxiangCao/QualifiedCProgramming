From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P082_1989E_distance_to_different_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P082_1989E_distance_to_different_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_lib.
Local Open Scope sac.

(* Part 15: remaining safety proofs. *)
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part1.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part2.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part3.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part4.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part5.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part6.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part7.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part8.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part9.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part10.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part11.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part12.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part13.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_proof_manual_part14.

Lemma proof_of_solver_safety_wit_1_split_goal_1 : solver_safety_wit_1_split_goal_1.
Proof.
  (* Keep this proof independently timed from the previous-round byte cache. *)
  LLM_pre_process ltac:(
    unfold Zmin in *;
    pose proof (Z.le_min_r n 10);
    lia).
Qed.

Lemma proof_of_solver_safety_wit_1_split_goal_2 : solver_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_32_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_32_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_35_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_35_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_42_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_42_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_46_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_46_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_52_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_52_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_58_split_goal_1 : solver_safety_wit_58_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353))] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hrem;
      apply Z.abs_lt in Hrem
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_58_split_goal_2 : solver_safety_wit_58_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353))] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hrem;
      apply Z.abs_lt in Hrem
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_58_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_58_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_64_split_goal_1 : solver_safety_wit_64_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353))] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hrem;
      apply Z.abs_lt in Hrem
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_64_split_goal_2 : solver_safety_wit_64_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353))] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hrem;
      apply Z.abs_lt in Hrem
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_64_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_64_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_70_split_goal_1 : solver_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_70_split_goal_2 : solver_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_70 : solver_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_1 : solver_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_2 : solver_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_75 : solver_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_80_split_goal_1 : solver_safety_wit_80_split_goal_1.
Proof.
  (* Keep preprocessing arithmetic deterministic and bounded. *)
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_80_split_goal_2 : solver_safety_wit_80_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_80 : solver_safety_wit_80.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_80_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_80_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_85_split_goal_1 : solver_safety_wit_85_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_85_split_goal_2 : solver_safety_wit_85_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | H : P082ColumnProgress _ _ _ _ _ _ |- _ =>
      destruct H as [[[Hdl [Hpl [Hrange [Hbase1 Hbase0]]]] Hold] Hcur]
  end.
  pose proof (Hrange ((i - 1) * W + j) ltac:(rewrite Hdl; lia)) as [_ Hpref].
  rewrite (Znth_replace_Znth_Same 0 dl) by (rewrite Hdl; lia).
  match goal with
  | |- context [((?r % 998244353 + 998244353) % 998244353)] =>
      pose proof (Z.rem_bound_abs r 998244353 ltac:(lia)) as Hinner;
      apply Z.abs_lt in Hinner;
      pose proof (Z.rem_bound_pos (r % 998244353 + 998244353) 998244353
        ltac:(lia) ltac:(lia)) as Houter
  end.
  dump_pre_spatial.
  unfold P082Modulus in Hpref.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_85 : solver_safety_wit_85.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_85_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_85_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_102_split_goal_1 : solver_safety_wit_102_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst W.
  unfold P082SemanticColumns in PreH21.
  pose proof (PreH21 k n ltac:(lia) ltac:(lia)) as Hcell1.
  pose proof (PreH21 (k - 1) (n - 2) ltac:(lia) ltac:(lia)) as Hcell2.
  pose proof (PreH21 k (n - 2) ltac:(lia) ltac:(lia)) as Hcell3.
  unfold P082SemanticCell in Hcell1, Hcell2, Hcell3.
  destruct Hcell1 as [Hcell1 _].
  destruct Hcell2 as [Hcell2 _].
  destruct Hcell3 as [Hcell3 _].
  unfold P082Index in Hcell1, Hcell2, Hcell3.
  pose proof (P082Norm_range
    (if Z_lt_dec k k
     then P082ExactCoreCount n k
     else P082SaturatedCoreCount n k)) as Hr1.
  pose proof (P082Norm_range
    (if Z_lt_dec (k - 1) k
     then P082ExactCoreCount (n - 2) (k - 1)
     else P082SaturatedCoreCount (n - 2) k)) as Hr2.
  pose proof (P082Norm_range
    (if Z_lt_dec k k
     then P082ExactCoreCount (n - 2) k
     else P082SaturatedCoreCount (n - 2) k)) as Hr3.
  rewrite <- Hcell1 in Hr1.
  rewrite <- Hcell2 in Hr2.
  rewrite <- Hcell3 in Hr3.
  unfold P082Modulus in Hr1, Hr2, Hr3.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_102_split_goal_2 : solver_safety_wit_102_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst W.
  unfold P082SemanticColumns in PreH21.
  pose proof (PreH21 k n ltac:(lia) ltac:(lia)) as Hcell1.
  pose proof (PreH21 (k - 1) (n - 2) ltac:(lia) ltac:(lia)) as Hcell2.
  pose proof (PreH21 k (n - 2) ltac:(lia) ltac:(lia)) as Hcell3.
  unfold P082SemanticCell in Hcell1, Hcell2, Hcell3.
  destruct Hcell1 as [Hcell1 _].
  destruct Hcell2 as [Hcell2 _].
  destruct Hcell3 as [Hcell3 _].
  unfold P082Index in Hcell1, Hcell2, Hcell3.
  pose proof (P082Norm_range
    (if Z_lt_dec k k
     then P082ExactCoreCount n k
     else P082SaturatedCoreCount n k)) as Hr1.
  pose proof (P082Norm_range
    (if Z_lt_dec (k - 1) k
     then P082ExactCoreCount (n - 2) (k - 1)
     else P082SaturatedCoreCount (n - 2) k)) as Hr2.
  pose proof (P082Norm_range
    (if Z_lt_dec k k
     then P082ExactCoreCount (n - 2) k
     else P082SaturatedCoreCount (n - 2) k)) as Hr3.
  rewrite <- Hcell1 in Hr1.
  rewrite <- Hcell2 in Hr2.
  rewrite <- Hcell3 in Hr3.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_102 : solver_safety_wit_102.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_102_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_102_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_104_split_goal_1 : solver_safety_wit_104_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst W.
  unfold P082SemanticColumns in PreH21.
  pose proof (PreH21 k n ltac:(lia) ltac:(lia)) as Hcell1.
  pose proof (PreH21 (k - 1) (n - 2) ltac:(lia) ltac:(lia)) as Hcell2.
  unfold P082SemanticCell in Hcell1, Hcell2.
  destruct Hcell1 as [Hcell1 _].
  destruct Hcell2 as [Hcell2 _].
  unfold P082Index in Hcell1, Hcell2.
  pose proof (P082Norm_range
    (if Z_lt_dec k k
     then P082ExactCoreCount n k
     else P082SaturatedCoreCount n k)) as Hr1.
  pose proof (P082Norm_range
    (if Z_lt_dec (k - 1) k
     then P082ExactCoreCount (n - 2) (k - 1)
     else P082SaturatedCoreCount (n - 2) k)) as Hr2.
  rewrite <- Hcell1 in Hr1.
  rewrite <- Hcell2 in Hr2.
  unfold P082Modulus in Hr1, Hr2.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_104_split_goal_2 : solver_safety_wit_104_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst W.
  unfold P082SemanticColumns in PreH21.
  pose proof (PreH21 k n ltac:(lia) ltac:(lia)) as Hcell1.
  pose proof (PreH21 (k - 1) (n - 2) ltac:(lia) ltac:(lia)) as Hcell2.
  unfold P082SemanticCell in Hcell1, Hcell2.
  destruct Hcell1 as [Hcell1 _].
  destruct Hcell2 as [Hcell2 _].
  unfold P082Index in Hcell1, Hcell2.
  pose proof (P082Norm_range
    (if Z_lt_dec k k
     then P082ExactCoreCount n k
     else P082SaturatedCoreCount n k)) as Hr1.
  pose proof (P082Norm_range
    (if Z_lt_dec (k - 1) k
     then P082ExactCoreCount (n - 2) (k - 1)
     else P082SaturatedCoreCount (n - 2) k)) as Hr2.
  rewrite <- Hcell1 in Hr1.
  rewrite <- Hcell2 in Hr2.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_104 : solver_safety_wit_104.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_104_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_104_split_goal_2.
Qed.
