From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019 Require Import P5019_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019 Require Import P5019_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib.
Local Open Scope sac.

Lemma proof_of_P5019_safety_wit_5_split_goal_1 : P5019_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (road_height_bounds__initialization_safety input i PreH14 PreH15 ltac:(lia)) as Hbounds.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P5019_safety_wit_5_split_goal_2 : P5019_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_P5019_safety_wit_5 : P5019_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P5019_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_P5019_safety_wit_5_split_goal_2.
Qed. 

Lemma proof_of_P5019_entail_wit_1_split_goal_1 : P5019_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zsublist_nil by lia.
  apply road_empty_min__initialization_safety.
Qed.

Lemma proof_of_P5019_entail_wit_1 : P5019_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P5019_entail_wit_1_split_goal_1.
Qed. 

Lemma proof_of_P5019_entail_wit_2_1_split_goal_1 : P5019_entail_wit_2_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof (road_minimum_prefix_step__optimality input i answer PreH14 PreH5 PreH13) as Hstep.
 all: assert (Hp : previous=(if Z.eq_dec i 0 then 0 else Znth(i-1)input 0)) by (destruct(Z.eq_dec i 0);lia).
 all: rewrite <- Hp in Hstep.
 all: rewrite Z.max_r in Hstep by lia.
 all: try rewrite PreH9 in Hstep.
 all: try (assert (Hi0:i=0) by lia; rewrite PreH10 in Hstep).
 all: exact Hstep.
Qed.

Lemma proof_of_P5019_entail_wit_2_1_split_goal_2 : P5019_entail_wit_2_1_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof(nth_bounds__optimality input i PreH14 PreH15) as Hbounds.
 all: try rewrite PreH9 in Hbounds.
 all: lia.
Qed.

Lemma proof_of_P5019_entail_wit_2_1_split_goal_3 : P5019_entail_wit_2_1_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: replace ((i+1)-1) with i by lia.
 all: reflexivity.
Qed.

Lemma proof_of_P5019_entail_wit_2_1_split_goal_4 : P5019_entail_wit_2_1_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof(nth_bounds__optimality input i PreH14 PreH15) as Hbounds.
 all: try rewrite PreH9 in Hbounds.
 all: lia.
Qed.

Lemma proof_of_P5019_entail_wit_2_1 : P5019_entail_wit_2_1.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P5019_entail_wit_2_1_split_goal_1.
 - Goal_apply proof_of_P5019_entail_wit_2_1_split_goal_2.
 - Goal_apply proof_of_P5019_entail_wit_2_1_split_goal_3.
 - Goal_apply proof_of_P5019_entail_wit_2_1_split_goal_4.
Qed. 

Lemma proof_of_P5019_entail_wit_2_2_split_goal_1 : P5019_entail_wit_2_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof (road_minimum_prefix_step__optimality input i answer PreH14 PreH5 PreH13) as Hstep.
 all: assert (Hp : previous=(if Z.eq_dec i 0 then 0 else Znth(i-1)input 0)) by (destruct(Z.eq_dec i 0);lia).
 all: rewrite <- Hp in Hstep.
 all: rewrite Z.max_r in Hstep by lia.
 all: try rewrite PreH9 in Hstep.
 all: try (assert (Hi0:i=0) by lia; rewrite PreH10 in Hstep).
 all: exact Hstep.
Qed.

Lemma proof_of_P5019_entail_wit_2_2_split_goal_2 : P5019_entail_wit_2_2_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof(nth_bounds__optimality input i PreH14 PreH15) as Hbounds.
 all: try rewrite PreH9 in Hbounds.
 all: lia.
Qed.

Lemma proof_of_P5019_entail_wit_2_2_split_goal_3 : P5019_entail_wit_2_2_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof(nth_bounds__optimality input i PreH14 PreH15) as Hbounds.
 all: try rewrite PreH9 in Hbounds.
 all: lia.
Qed.

Lemma proof_of_P5019_entail_wit_2_2 : P5019_entail_wit_2_2.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P5019_entail_wit_2_2_split_goal_1.
 - Goal_apply proof_of_P5019_entail_wit_2_2_split_goal_2.
 - Goal_apply proof_of_P5019_entail_wit_2_2_split_goal_3.
Qed. 

Lemma proof_of_P5019_entail_wit_2_3_split_goal_1 : P5019_entail_wit_2_3_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof (road_minimum_prefix_step__optimality input i answer PreH14 PreH5 PreH13) as Hstep.
 all: assert (Hp : previous=(if Z.eq_dec i 0 then 0 else Znth(i-1)input 0)) by (destruct(Z.eq_dec i 0);lia).
 all: rewrite <- Hp in Hstep.
 all: rewrite Z.max_l in Hstep by lia.
 all: replace (answer+0) with answer in Hstep by lia.
 all: try rewrite PreH9 in Hstep.
 all: try (assert (Hi0:i=0) by lia; rewrite PreH10 in Hstep).
 all: exact Hstep.
Qed.

Lemma proof_of_P5019_entail_wit_2_3_split_goal_2 : P5019_entail_wit_2_3_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: replace ((i+1)-1) with i by lia.
 all: reflexivity.
Qed.

Lemma proof_of_P5019_entail_wit_2_3_split_goal_3 : P5019_entail_wit_2_3_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof(nth_bounds__optimality input i PreH14 PreH15) as Hbounds.
 all: try rewrite PreH9 in Hbounds.
 all: lia.
Qed.

Lemma proof_of_P5019_entail_wit_2_3 : P5019_entail_wit_2_3.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P5019_entail_wit_2_3_split_goal_1.
 - Goal_apply proof_of_P5019_entail_wit_2_3_split_goal_2.
 - Goal_apply proof_of_P5019_entail_wit_2_3_split_goal_3.
Qed. 

Lemma proof_of_P5019_entail_wit_2_4_split_goal_1 : P5019_entail_wit_2_4_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof (road_minimum_prefix_step__optimality input i answer PreH14 PreH5 PreH13) as Hstep.
 all: assert (Hp : previous=(if Z.eq_dec i 0 then 0 else Znth(i-1)input 0)) by (destruct(Z.eq_dec i 0);lia).
 all: rewrite <- Hp in Hstep.
 all: rewrite Z.max_l in Hstep by lia.
 all: replace (answer+0) with answer in Hstep by lia.
 all: try rewrite PreH9 in Hstep.
 all: try (assert (Hi0:i=0) by lia; rewrite PreH10 in Hstep).
 all: exact Hstep.
Qed.

Lemma proof_of_P5019_entail_wit_2_4_split_goal_2 : P5019_entail_wit_2_4_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 all: pose proof(nth_bounds__optimality input i PreH14 PreH15) as Hbounds.
 all: try rewrite PreH9 in Hbounds.
 all: lia.
Qed.

Lemma proof_of_P5019_entail_wit_2_4 : P5019_entail_wit_2_4.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P5019_entail_wit_2_4_split_goal_1.
 - Goal_apply proof_of_P5019_entail_wit_2_4_split_goal_2.
Qed. 

Lemma proof_of_P5019_return_wit_1_split_goal_1 : P5019_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_P5019_return_wit_1 : P5019_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength depth n input).
  Intros_p Hlength.
  assert (Hi : i = n) by lia.
  subst i.
  rewrite <- Hlength in PreH12.
  rewrite sublist_self in PreH12 by reflexivity.
  apply _derivable1_andp_intros.
  - dump_pre_spatial. exact PreH12.
  - cancel.
Qed. 

