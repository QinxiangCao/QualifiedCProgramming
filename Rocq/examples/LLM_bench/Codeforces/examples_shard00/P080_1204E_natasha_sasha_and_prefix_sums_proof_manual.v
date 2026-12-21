From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P080_1204E_natasha_sasha_and_prefix_sums_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P080_1204E_natasha_sasha_and_prefix_sums_c_program.
#[local] Existing Instance P080_1204E_natasha_sasha_and_prefix_sums_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P080_1204E_natasha_sasha_and_prefix_sums_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib.
Local Open Scope sac.

Lemma proof_of_modpow_entail_wit_1_split_goal_1 : modpow_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Z.mul_1_l. reflexivity.
Qed.

Lemma proof_of_modpow_entail_wit_1 : modpow_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modpow_entail_wit_1_split_goal_1.
Qed. 

Lemma proof_of_modpow_entail_wit_2_1_split_goal_1 : modpow_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite P080_odd_step__modpow by (assumption || lia). exact PreH9.
Qed.

Lemma proof_of_modpow_entail_wit_2_1_split_goal_2 : modpow_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (r*a_2) 998244853 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_modpow_entail_wit_2_1_split_goal_3 : modpow_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (r*a_2) 998244853 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_modpow_entail_wit_2_1_split_goal_4 : modpow_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (a_2*a_2) 998244853 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_modpow_entail_wit_2_1_split_goal_5 : modpow_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (a_2*a_2) 998244853 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_modpow_entail_wit_2_1_split_goal_6 : modpow_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (proj1 (P080_parity_shift__modpow e_2)).
  apply Z.le_trans with e_2; [apply Z.div_le_upper_bound; lia | exact PreH2].
Qed.

Lemma proof_of_modpow_entail_wit_2_1_split_goal_7 : modpow_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(idtac).
  apply Z.shiftr_nonneg. exact PreH1.
Qed.

Lemma proof_of_modpow_entail_wit_2_1 : modpow_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_modpow_entail_wit_2_1_split_goal_7.
Qed. 

Lemma proof_of_modpow_entail_wit_2_2_split_goal_1 : modpow_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite P080_even_step__modpow by (assumption || lia). exact PreH9.
Qed.

Lemma proof_of_modpow_entail_wit_2_2_split_goal_2 : modpow_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (a_2*a_2) 998244853 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_modpow_entail_wit_2_2_split_goal_3 : modpow_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (a_2*a_2) 998244853 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_modpow_entail_wit_2_2_split_goal_4 : modpow_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (proj1 (P080_parity_shift__modpow e_2)).
  apply Z.le_trans with e_2; [apply Z.div_le_upper_bound; lia | exact PreH2].
Qed.

Lemma proof_of_modpow_entail_wit_2_2_split_goal_5 : modpow_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  apply Z.shiftr_nonneg. exact PreH1.
Qed.

Lemma proof_of_modpow_entail_wit_2_2 : modpow_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modpow_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_modpow_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_modpow_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_modpow_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_modpow_entail_wit_2_2_split_goal_5.
Qed. 

Lemma proof_of_modpow_return_wit_1_split_goal_1 : modpow_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst e_2. rewrite Z.pow_0_r, Z.mul_1_r, Z.rem_small in PreH9 by lia. exact PreH9.
Qed.

Lemma proof_of_modpow_return_wit_1 : modpow_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modpow_return_wit_1_split_goal_1.
Qed. 

Lemma proof_of_solver_safety_wit_12_split_goal_1 : solver_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH10 (i - 1) ltac:(lia)) as Hr.
  rewrite Z.sub_0_r.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_12_split_goal_2 : solver_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH10 (i - 1) ltac:(lia)) as Hr.
  rewrite Z.sub_0_r.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_24_split_goal_1 : solver_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH13 (i - i) ltac:(lia)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_2 : solver_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH13 (i - i) ltac:(lia)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_41_split_goal_1 : solver_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH26 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH26 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_2 : solver_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH26 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH26 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_41_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_41_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_47_split_goal_1 : solver_safety_wit_47_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH30 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH30 (x*W+(y-1)) ltac:(lia)) as Hl.
  rewrite Znth_replace_Znth_Diff by lia.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_47_split_goal_2 : solver_safety_wit_47_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH30 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH30 (x*W+(y-1)) ltac:(lia)) as Hl.
  rewrite Znth_replace_Znth_Diff by lia.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_47_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_47_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_49_split_goal_1 : solver_safety_wit_49_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH30 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH30 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_49_split_goal_2 : solver_safety_wit_49_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH30 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH30 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_49_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_49_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_50_split_goal_1 : solver_safety_wit_50_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH28 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH28 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_50_split_goal_2 : solver_safety_wit_50_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH28 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH28 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_50_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_50_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_52_split_goal_1 : solver_safety_wit_52_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH28 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH28 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_52_split_goal_2 : solver_safety_wit_52_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH28 ((x-1)*W+y) ltac:(lia)) as Hu.
  pose proof (PreH28 (x*W+(y-1)) ltac:(lia)) as Hl.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_52_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_52_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_61_split_goal_1 : solver_safety_wit_61_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  pose proof (Z.rem_bound_pos ((Znth (x + y - 1) fl 0) * (Znth y il 0)) 998244853 ltac:(nia) ltac:(lia)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_61_split_goal_2 : solver_safety_wit_61_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  pose proof (Z.rem_bound_pos ((Znth (x + y - 1) fl 0) * (Znth y il 0)) 998244853 ltac:(nia) ltac:(lia)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_61_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_61_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_66_split_goal_1 : solver_safety_wit_66_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_66_split_goal_2 : solver_safety_wit_66_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_66 : solver_safety_wit_66.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_66_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_66_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_82_split_goal_1 : solver_safety_wit_82_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  pose proof (Z.rem_bound_pos ((Znth (x + y - 1) fl 0) * (Znth x il 0)) 998244853 ltac:(nia) ltac:(lia)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_82_split_goal_2 : solver_safety_wit_82_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  pose proof (Z.rem_bound_pos ((Znth (x + y - 1) fl 0) * (Znth x il 0)) 998244853 ltac:(nia) ltac:(lia)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_82 : solver_safety_wit_82.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_82_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_82_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_87_split_goal_1 : solver_safety_wit_87_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_87_split_goal_2 : solver_safety_wit_87_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | H : forall j : Z, 0 <= j < ?N + 1 -> (((0 <= Znth j ?fl 0 /\ Znth j ?fl 0 < 998244853) /\ 0 <= Znth j ?il 0) /\ Znth j ?il 0 < 998244853) |- _ =>
      pose proof (H (x + y - 1) ltac:(lia)) as Ha;
      pose proof (H x ltac:(lia)) as Hb;
      pose proof (H y ltac:(lia)) as Hc;
      pose proof (H (x + y - 1 - x) ltac:(lia)) as Hd;
      pose proof (H (x + y - 1 - y) ltac:(lia)) as He
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_87 : solver_safety_wit_87.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_87_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_87_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_95_split_goal_1 : solver_safety_wit_95_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH30 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH30 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_95_split_goal_2 : solver_safety_wit_95_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH30 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH30 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_95 : solver_safety_wit_95.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_95_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_95_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_97_split_goal_1 : solver_safety_wit_97_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH30 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH30 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_97_split_goal_2 : solver_safety_wit_97_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH30 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH30 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_97 : solver_safety_wit_97.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_97_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_97_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_98_split_goal_1 : solver_safety_wit_98_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH28 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH28 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_98_split_goal_2 : solver_safety_wit_98_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH28 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH28 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_98 : solver_safety_wit_98.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_98_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_98_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_100_split_goal_1 : solver_safety_wit_100_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH28 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH28 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_100_split_goal_2 : solver_safety_wit_100_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH28 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH28 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_100 : solver_safety_wit_100.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_100_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_100_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_109_split_goal_1 : solver_safety_wit_109_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH27 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH27 y ltac:(lia)) as B2.
  pose proof (PreH27 (x+y-1-y) ltac:(lia)) as B3.
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (Znth (x+y-1) fl 0 * Znth y il 0) 998244853 ltac:(lia)) as BM.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_109_split_goal_2 : solver_safety_wit_109_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH27 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH27 y ltac:(lia)) as B2.
  pose proof (PreH27 (x+y-1-y) ltac:(lia)) as B3.
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (Znth (x+y-1) fl 0 * Znth y il 0) 998244853 ltac:(lia)) as BM.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_109 : solver_safety_wit_109.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_109_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_109_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_114_split_goal_1 : solver_safety_wit_114_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH27 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH27 y ltac:(lia)) as B2.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_114_split_goal_2 : solver_safety_wit_114_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH27 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH27 y ltac:(lia)) as B2.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_114 : solver_safety_wit_114.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_114_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_114_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_130_split_goal_1 : solver_safety_wit_130_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH29 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH29 x ltac:(lia)) as B2.
  pose proof (PreH29 (x+y-1-x) ltac:(lia)) as B3.
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (Znth (x+y-1) fl 0 * Znth x il 0) 998244853 ltac:(lia)) as BM.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_130_split_goal_2 : solver_safety_wit_130_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH29 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH29 x ltac:(lia)) as B2.
  pose proof (PreH29 (x+y-1-x) ltac:(lia)) as B3.
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (Znth (x+y-1) fl 0 * Znth x il 0) 998244853 ltac:(lia)) as BM.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_130 : solver_safety_wit_130.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_130_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_130_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_135_split_goal_1 : solver_safety_wit_135_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH29 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH29 x ltac:(lia)) as B2.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_135_split_goal_2 : solver_safety_wit_135_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (PreH29 (x+y-1) ltac:(lia)) as B1.
  pose proof (PreH29 x ltac:(lia)) as B2.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_135 : solver_safety_wit_135.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_135_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_135_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_144_split_goal_1 : solver_safety_wit_144_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_144_split_goal_2 : solver_safety_wit_144_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with |- context [Z.rem ?a 998244853] => let H := fresh "Hmod" in pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as H; let z := fresh "residue" in remember (Z.rem a 998244853) as z in * end.
  repeat rewrite Z.abs_lt in *; cbn [Z.abs] in *.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_144 : solver_safety_wit_144.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_144_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_144_split_goal_2.
Qed. 

Lemma proof_of_solver_safety_wit_150_split_goal_1 : solver_safety_wit_150_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH30 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH30 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_150_split_goal_2 : solver_safety_wit_150_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Z.rem ?a 998244853] =>
    let Hr := fresh "Hr" in
    pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Hr;
    change (Z.abs (Z.rem a 998244853) < 998244853) in Hr;
    apply Z.abs_lt in Hr;
    let r := fresh "r" in remember (Z.rem a 998244853) as r in |- *
  end.
  all: try (pose proof (PreH30 (((x - 1) * W) + y) ltac:(lia)) as Hu;
            pose proof (PreH30 ((x * W) + (y - 1)) ltac:(lia)) as Hl).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_150 : solver_safety_wit_150.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_150_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_150_split_goal_2.
Qed. 

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
LLM_pre_process ltac:(idtac).
Exists (1 :: nil).
split_pure_spatial.
- cancel (Int64Array.undef_seg retval 1 (n + m + 1)).
  cancel (Int64Array.undef_full retval_2 (n + m + 1)).
  apply (Int64Array.seg_single retval 0 1).
- split_pures; dump_pre_spatial; try lia; try reflexivity.
  intros j Hj. assert (j=0) by lia. subst j.
  rewrite P080Factorial_zero. cbn. lia.
Qed. 

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec j i).
  - rewrite app_Znth1 by lia. apply PreH10. lia.
  - assert (j=i) by lia. subst j. rewrite app_Znth2 by lia.
    rewrite PreH9, Z.sub_diag, Znth0_cons.
    replace (i-1-0) with (i-1) by lia.
    pose proof (PreH10 (i-1) ltac:(lia)) as [[Hval Hlo] Hhi].
    rewrite Z.rem_mod_nonneg by nia.
    pose proof (Z.mod_pos_bound (Znth (i-1) fl 0 * i) 998244853 ltac:(lia)).
    split; [split|]; try lia.
    rewrite Hval, P080_factorial_rem__inverse_factorials, Z.mul_mod_idemp_l by lia.
    rewrite P080_factorial_rem__inverse_factorials.
    replace i with ((i-1)+1) at 3 by lia.
    rewrite P080Factorial_succ by lia. f_equal. ring.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
LLM_pre_process ltac:(idtac).
rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed. 

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  LLM_pre_process ltac:(auto).
  assert (Hi : i = N+1) by (clear - PreH4 PreH11; lia). rewrite Hi in *.
  Exists fl (retval :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.seg_to_full fac 0 (N+1) fl).
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
    sep_apply_l_atomic (Int64Array.seg_single ifac N retval).
    cancel (Int64Array.full fac (N+1) fl).
    cancel (Int64Array.undef_seg ifac 0 N).
    cancel (Int64Array.seg ifac N (N+1) (retval :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try solve [match goal with |- _ <= _ => clear PreH1; lia | |- _ = _ => clear PreH1; lia end].
    + rewrite Zlength_cons, Zlength_nil. clear PreH1. lia.
    + unfold P080Factorials. intros j Hj. specialize (PreH13 j Hj). rewrite P080_factorial_rem__inverse_factorials in PreH13. tauto.
    + unfold P080InverseFactorials. intros j Hj.
      assert (j=N) by (clear - Hj; lia). subst j. replace (N-N) with 0 by ring.
      rewrite Znth0_cons. rewrite PreH1.
      rewrite P080_pow_rem__inverse_factorials.
      2: { replace (N-0) with N by ring. exact (proj2 (proj1 (PreH13 N ltac:(clear - PreH5 PreH6 PreH8; lia)))). }
      replace (N-0) with N by ring.
      rewrite (proj1 (proj1 (PreH13 N ltac:(clear - PreH5 PreH6 PreH8; lia)))).
      rewrite P080_factorial_rem__inverse_factorials.
      apply P080_pow_mod_congruence__inverse_factorials; clear PreH1; lia.
    + intros j Hj. specialize (PreH13 j Hj). tauto.
    + intros j Hj. assert (j=0) by (clear - Hj; lia). subst j. rewrite Znth0_cons. clear PreH1. lia.
Qed. 

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  LLM_pre_process ltac:(auto).
  replace (i-i) with 0 by lia.
  rewrite Z.rem_mod_nonneg by (pose proof (PreH13 0 ltac:(lia)); nia).
  Exists fl (((Znth 0 il 0*i) mod 998244853)::il).
  split_pure_spatial.
  - rewrite (Int64Array.seg_unfold ifac (i-1) (N+1) il ((Znth 0 il 0*i) mod 998244853)).
    replace (i-1+1) with i by lia.
    cancel (Int64Array.full fac (N+1) fl).
    cancel (Int64Array.undef_seg ifac 0 (i-1)).
    cancel (Int64Array.seg ifac i (N+1) il).
    cancel ((ifac+(i-1)*sizeof(INT64)) # Int64 |-> ((Znth 0 il 0*i) mod 998244853)).
  - split_pures; dump_pre_spatial; try assumption; try solve [match goal with |- _ <= _ => lia | |- _ = _ => lia end].
    + rewrite Zlength_cons. lia.
    + unfold P080InverseFactorials in *. intros j Hj.
      destruct (Z.eq_dec j (i-1)) as [-> | Hneq].
      * replace (i-1-(i-1)) with 0 by lia. rewrite Znth0_cons.
        specialize (PreH11 i ltac:(lia)).
        replace (i-i) with 0 in PreH11 by ring. rewrite PreH11.
        apply P080_inverse_down__inverse_factorials. clear PreH11. lia.
      * rewrite Znth_cons by lia.
        replace (j-(i-1)-1) with (j-i) by lia. apply PreH11. lia.
    + intros j Hj. destruct (Z.eq_dec j 0) as [-> | Hj0].
      * rewrite Znth0_cons. apply Z.mod_pos_bound. lia.
      * rewrite Znth_cons by lia. apply PreH13. lia.
Qed. 

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
LLM_pre_process ltac:(idtac).
subst i.
Exists fl il (repeat_Z 0 ((n+1)*(m+1))) (repeat_Z 0 ((n+1)*(m+1))).
split_pure_spatial.
- sep_apply_l_atomic (Int64Array.seg_to_full ifac 0 (N+1) il).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  cancel.
- split_pures; dump_pre_spatial; try lia; try assumption.
  all: try (unfold repeat_Z; rewrite Zlength_correct, repeat_length, Z2Nat.id by nia; reflexivity).
  all: intros j Hj.
  all: try (specialize (PreH14 j Hj); specialize (PreH15 j ltac:(lia)); tauto).
  all: try (unfold repeat_Z, Znth; rewrite nth_repeat; lia).
Qed. 

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  rewrite Znth_replace_Znth_Diff by (try nia; lia). apply PreH19. lia.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  replace (0*W+y) with y by lia.
  destruct (Z.eq_dec j y) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by nia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by nia. apply PreH18. lia.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_3 : solver_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  pose proof (PreH15 j H) as [[Hlo Hhi] Hd].
  replace (0*W+y) with y by lia.
  destruct (Z.eq_dec j y) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by nia. repeat split; lia.
  - rewrite Znth_replace_Znth_Diff by nia. apply PreH15. exact H.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_4 : solver_entail_wit_6_split_goal_4.
Proof.
LLM_pre_process ltac:(idtac).
rewrite Zlength_replace_Znth. rewrite <- PreH3. exact PreH10.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_4.
Qed. 

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Ey : y = m + 1) by lia.
  unfold P080Tables. intros r c Hr Hc.
  assert (EW : W = m + 1) by lia.
  assert (B : 0 <= r * (m + 1) + c < (n + 1) * W).
  { rewrite EW. apply P080_flat_bounds__table_boundaries; assumption. }
  split.
  - intros E. assert (Er : r = 0) by lia. subst r.
    replace (0 * (m + 1) + c) with c by ring.
    rewrite PreH18 by lia. rewrite PreH20 by nia.
    pose proof (P080_spec_boundaries__table_boundaries c ltac:(lia)) as [Hs [Hk _]]. split; [symmetry; exact Hk|exact Hs].
  - intros E. split; [apply PreH19|apply PreH20]; nia.
Qed.





Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
Qed. 

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
Qed. 

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  intros r c Hr Hc.
  assert (B : 0 <= r * (m + 1) + c < Zlength dl).
  { rewrite PreH17, PreH9. apply P080_flat_bounds__table_boundaries; assumption. }
  assert (Bx : 0 <= x * (m + 1) + 0 < Zlength dl).
  { rewrite PreH17, PreH9. apply P080_flat_bounds__table_boundaries; lia. }
  specialize (PreH24 r c Hr Hc). destruct PreH24 as [Old Future].
  destruct (Z.eq_dec (r * (m + 1) + c) (x * (m + 1) + 0)) as [E|E].
  - pose proof (P080_flat_index_injective__table_boundaries m r c x 0 PreH12 Hc ltac:(lia) E) as [Er Ec]. subst r c.
    split.
    + intros _. rewrite Znth_replace_Znth_Same by assumption.
      specialize (Future ltac:(right; split; lia)).
      pose proof (P080_spec_boundaries__table_boundaries x ltac:(lia)) as H.
      destruct Future as [K0 D0]. rewrite K0. split; [symmetry; apply H; lia|tauto].
    + intros F. lia.
  - rewrite Znth_replace_Znth_Diff by (try assumption; lia).
    split.
    + intros F. apply Old. destruct F as [F|[F G]]; [auto|].
      assert (c=0) by lia. subst r c. contradiction.
    + intros F. apply Future. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_2 : solver_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  destruct (Z.eq_dec j (x * W + 0)) as [E|E].
  - subst j. rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH21 (x * W + 0) ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH21. assumption.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_3 : solver_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Zlength_replace_Znth, PreH17, PreH9. reflexivity.
Qed.







Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_3.
Qed. 

Lemma proof_of_solver_entail_wit_10_split_goal_1 : solver_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_2 : solver_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_3 : solver_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_10_split_goal_1.
  Goal_apply proof_of_solver_entail_wit_10_split_goal_2.
  Goal_apply proof_of_solver_entail_wit_10_split_goal_3.
Qed. 

Lemma proof_of_solver_entail_wit_11_1_split_goal_1 : solver_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst W N.
  match goal with H : P080Tables _ _ _ _ _ _ |- _ => pose proof H as HT end.
  destruct (HT (x-1) y ltac:(lia) ltac:(lia)) as [Hup _].
  specialize (Hup ltac:(left; lia)). destruct Hup as [HKup HDup].
  destruct (HT x (y-1) ltac:(lia) ltac:(lia)) as [Hleft _].
  specialize (Hleft ltac:(right; split; lia)). destruct Hleft as [HKleft HDleft].
  rewrite Znth_replace_Znth_Diff by nia.
  replace (x+y-1-y) with (x-1) by lia.
  replace (x+y-1-x) with (y-1) by lia.
  eapply P080_table_step__dp_semantics; try eassumption; try lia.
  - rewrite HKup, HKleft.
    pose proof (P080ZeroCount_range (x-1) y).
    pose proof (P080ZeroCount_range x (y-1)).
    rewrite Z.rem_mod_nonneg by lia.
    symmetry. apply P080_zero_count_recurrence__dp_semantics; lia.
  - eapply P080_cell_value__dp_semantics with (N:=n+m); try eassumption; lia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_2 : solver_entail_wit_11_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec j (x*W+y)) as [Heq|Hneq].
  - subst j. rewrite !Znth_replace_Znth_Same by lia.
    pose proof (PreH30 ((x-1)*W+y) ltac:(lia)) as [[Hk1 _] _].
    pose proof (PreH30 (x*W+(y-1)) ltac:(lia)) as [[Hk2 _] _].
    assert (Hsum : 0 <= (Znth ((x-1)*W+y) kl 0 + Znth (x*W+(y-1)) kl 0) % 998244853 < 998244853).
    { apply Z.rem_bound_pos; lia. }
    repeat split; try lia;
    match goal with |- context[Z.rem (Z.rem ?a 998244853 + 998244853) 998244853] =>
      pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Ha;
      change (Z.abs (a % 998244853) < 998244853) in Ha;
      apply Z.abs_lt in Ha;
      pose proof (Z.rem_bound_pos (a % 998244853 + 998244853) 998244853 ltac:(lia) ltac:(lia)); lia
    end.
  - repeat rewrite Znth_replace_Znth_Diff by lia. apply PreH30. exact H.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_3 : solver_entail_wit_11_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Zlength_replace_Znth. nia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_4 : solver_entail_wit_11_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Zlength_replace_Znth. nia.
Qed.





Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_4.
Qed. 

Lemma proof_of_solver_entail_wit_11_2_split_goal_1 : solver_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst W N.
  match goal with H : P080Tables _ _ _ _ _ _ |- _ => pose proof H as HT end.
  destruct (HT (x-1) y ltac:(lia) ltac:(lia)) as [Hup _].
  specialize (Hup ltac:(left; lia)). destruct Hup as [HKup HDup].
  destruct (HT x (y-1) ltac:(lia) ltac:(lia)) as [Hleft _].
  specialize (Hleft ltac:(right; split; lia)). destruct Hleft as [HKleft HDleft].
  destruct (HT x y ltac:(lia) ltac:(lia)) as [_ Hcur].
  specialize (Hcur ltac:(right; split; lia)). destruct Hcur as [HKcur HDcur].
  replace (x+y-1-y) with (x-1) by lia.
  replace (x+y-1-x) with (y-1) by lia.
  eapply P080_table_step_D__dp_semantics; try eassumption; try lia.
  - rewrite P080_zero_count_impossible__dp_semantics by lia. exact HKcur.
  - eapply P080_cell_value__dp_semantics with (N:=n+m); try eassumption; lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_2 : solver_entail_wit_11_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec j (x*W+y)) as [Heq|Hneq].
  - subst j. rewrite !Znth_replace_Znth_Same by lia.
    pose proof (PreH30 ((x-1)*W+y) ltac:(lia)) as [[Hk1 _] _].
    pose proof (PreH30 (x*W+(y-1)) ltac:(lia)) as [[Hk2 _] _].
    assert (Hsum : 0 <= (Znth ((x-1)*W+y) kl 0 + Znth (x*W+(y-1)) kl 0) % 998244853 < 998244853).
    { apply Z.rem_bound_pos; lia. }
    pose proof (PreH30 (x*W+y) H) as [[Hkcur _] _].
    repeat split; try lia;
    match goal with |- context[Z.rem (Z.rem ?a 998244853 + 998244853) 998244853] =>
      pose proof (Z.rem_bound_abs a 998244853 ltac:(lia)) as Ha;
      change (Z.abs (a % 998244853) < 998244853) in Ha;
      apply Z.abs_lt in Ha;
      pose proof (Z.rem_bound_pos (a % 998244853 + 998244853) 998244853 ltac:(lia) ltac:(lia)); lia
    end.
  - repeat rewrite Znth_replace_Znth_Diff by lia. apply PreH30. exact H.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_3 : solver_entail_wit_11_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Zlength_replace_Znth. nia.
Qed.



Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_3.
Qed. 

Lemma proof_of_solver_entail_wit_12_split_goal_1 : solver_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold P080Tables in *.
  intros r c Hr Hc.
  specialize (PreH20 r c Hr Hc).
  destruct PreH20 as [Hdone Hfuture].
  split; intros Hfront.
  - apply Hdone. lia.
  - apply Hfuture. lia.
Qed.





Lemma proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_12_split_goal_1.
Qed. 

Lemma proof_of_solver_entail_wit_13_split_goal_1 : solver_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_13_split_goal_1.
Qed. 

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hx : x = n + 1) by lia.
  subst x. eapply P080Tables_exit; eauto.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed. 

Lemma proof_of_solver_partial_solve_wit_7_pure_split_goal_1 : solver_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH16 ((n + m) - 0) ltac:(lia)) as Hr.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_7_pure_split_goal_2 : solver_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (PreH16 ((n + m) - 0) ltac:(lia)) as Hr.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_7_pure : solver_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_7_pure_split_goal_2.
Qed. 
