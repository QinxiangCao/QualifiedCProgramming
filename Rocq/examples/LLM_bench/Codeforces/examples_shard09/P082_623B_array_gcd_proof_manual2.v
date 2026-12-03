From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P082_623B_array_gcd_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P082_623B_array_gcd_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib.
Local Open Scope sac.

Lemma proof_of_cost_for_prime_safety_wit_76_split_goal_1 : cost_for_prime_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  destruct (Z_le_gt_dec cutFresh cutAfterKeep) as [Hle | Hgt].
  - rewrite Z.min_l in * by lia.
    replace (Z.min cutFresh cutAfterKeep) with cutFresh
      by (symmetry; apply Z.min_l; lia).
    dump_pre_spatial; lia.
  - replace (Z.min cutFresh cutAfterKeep) with cutAfterKeep in *
      by (symmetry; apply Z.min_r; lia).
    dump_pre_spatial; lia.
Qed.

Lemma proof_of_cost_for_prime_safety_wit_76_split_goal_2 : cost_for_prime_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_cost_for_prime_safety_wit_76 : cost_for_prime_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_cost_for_prime_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_1_split_goal_1 : cost_for_prime_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (CostForPrimeState values a b p 0 0 0 INF INF).
  apply cost_for_prime_state_init__cfp_core_init_elemcost.
Qed.



Lemma proof_of_cost_for_prime_entail_wit_1 : cost_for_prime_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_2_1_split_goal_1 : cost_for_prime_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH10 i ltac:(lia)) as Hvalue.
  destruct (elem_cost_rem_mod__cfp_core_init_elemcost b p (Znth i values 0) ltac:(lia) PreH11) as [Hcost0 [Hcost1 [Hcost2 HcostInf]]].
  symmetry. apply Hcost0; assumption.
Qed.



Lemma proof_of_cost_for_prime_entail_wit_2_1 : cost_for_prime_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_2_2_split_goal_1 : cost_for_prime_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH11 i ltac:(lia)) as Hvalue.
  destruct (elem_cost_rem_mod__cfp_core_init_elemcost b p (Znth i values 0) ltac:(lia) PreH12) as [Hcost0 [Hcost1 [Hcost2 HcostInf]]].
  symmetry. apply Hcost1; assumption.
Qed.



Lemma proof_of_cost_for_prime_entail_wit_2_2 : cost_for_prime_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_2_3_split_goal_1 : cost_for_prime_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 i ltac:(lia)) as Hvalue.
  destruct (elem_cost_rem_mod__cfp_core_init_elemcost b p (Znth i values 0) ltac:(lia) PreH13) as [Hcost0 [Hcost1 [Hcost2 HcostInf]]].
  symmetry. apply Hcost2; assumption.
Qed.



Lemma proof_of_cost_for_prime_entail_wit_2_3 : cost_for_prime_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_2_4_split_goal_1 : cost_for_prime_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 i ltac:(lia)) as Hvalue.
  destruct (elem_cost_rem_mod__cfp_core_init_elemcost b p (Znth i values 0) ltac:(lia) PreH13) as [Hcost0 [Hcost1 [Hcost2 HcostInf]]].
  change (INF = ElemCost b p (Znth i values 0)).
  symmetry. apply HcostInf; assumption.
Qed.



Lemma proof_of_cost_for_prime_entail_wit_2_4 : cost_for_prime_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_3_1 : cost_for_prime_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  rewrite Z.min_l by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_3_2 : cost_for_prime_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  rewrite Z.min_l by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_3_3 : cost_for_prime_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hkeep : keep <= Zlength values * a + 2 * (Zlength values * b)).
  { pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                  cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH28)
      as [Hkeep _].
    apply Hkeep; exact PreH2. }
  assert (Hcost : 0 <= cost <= b).
  { rewrite PreH17.
    apply elemcost_bound__cfp_step_09; [lia |].
    rewrite <- PreH17; exact PreH1. }
  assert (Hsum : keep + cost <= 4611686018427387904) by nia.
  rewrite Z.min_r by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_4_1 : cost_for_prime_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  replace (Z.min 4611686018427387904 (cutFresh + a)) with 4611686018427387904 by (symmetry; apply Z.min_l; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_4_2 : cost_for_prime_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hfresh : cutFresh <= Zlength values * a + 2 * (Zlength values * b)).
  { pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                  cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH28)
      as [_ [Hfresh _]].
    apply Hfresh; exact PreH1. }
  assert (Hsum : cutFresh + a <= 4611686018427387904) by nia.
  replace (Z.min 4611686018427387904 (cutFresh + a)) with (cutFresh + a) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_1 : cost_for_prime_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hkeep : keep <= Zlength values * a + 2 * (Zlength values * b)).
  { pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                  cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH31)
      as [Hkeep _].
    apply Hkeep; exact PreH3. }
  assert (Hsum : keep + a <= 4611686018427387904) by nia.
  replace (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904))
    with (keep + a) by (symmetry; apply Z.max_l; lia).
  replace (Z.min (cutAfterKeep + a) (keep + a))
    with (cutAfterKeep + a) by (symmetry; apply Z.min_l; lia).
  replace (Z.min 4611686018427387904 (cutAfterKeep + a))
    with (cutAfterKeep + a) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_2 : cost_for_prime_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hmax : 4611686018427387904 <= Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)).
  { pose proof (Z.le_max_r (keep + a) (4611686018427387904 - i * 4611686018427387904)); lia. }
  replace (Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904))) with (cutAfterKeep + a) by (symmetry; apply Z.min_l; lia).
  replace (Z.min 4611686018427387904 (cutAfterKeep + a)) with (cutAfterKeep + a) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_3 : cost_for_prime_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  replace (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)) with (keep + a) by (symmetry; apply Z.max_l; lia).
  replace (Z.min (cutAfterKeep + a) (keep + a)) with (cutAfterKeep + a) by (symmetry; apply Z.min_l; lia).
  replace (Z.min 4611686018427387904 (cutAfterKeep + a)) with (cutAfterKeep + a) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_4 : cost_for_prime_entail_wit_5_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hmax : 4611686018427387904 <= Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)).
  { pose proof (Z.le_max_l (keep + a) (4611686018427387904 - i * 4611686018427387904)); lia. }
  assert (Hinner : 4611686018427387904 <= Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904))).
  { apply Z.min_glb; [lia | exact Hmax]. }
  replace (Z.min 4611686018427387904 (Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_5 : cost_for_prime_entail_wit_5_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hmax : 4611686018427387904 <= Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)).
  { pose proof (Z.le_max_r (keep + a) (4611686018427387904 - i * 4611686018427387904)); lia. }
  assert (Hinner : 4611686018427387904 <= Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904))).
  { apply Z.min_glb; [lia | exact Hmax]. }
  replace (Z.min 4611686018427387904 (Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_6 : cost_for_prime_entail_wit_5_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hkeep : keep <= Zlength values * a + 2 * (Zlength values * b)).
  { match goal with
    | HS : CostForPrimeState values a b p i keep cutFresh cutAfterKeep after,
      Hne : keep <> 4611686018427387904 |- _ =>
        pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) HS)
          as [Hbound _]; apply Hbound; exact Hne
    end. }
  assert (Hsum : keep + a <= 4611686018427387904) by nia.
  replace (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)) with (keep + a) by (symmetry; apply Z.max_l; lia).
  replace (Z.min (cutAfterKeep + a) (keep + a)) with (keep + a) by (symmetry; apply Z.min_r; lia).
  replace (Z.min 4611686018427387904 (keep + a)) with (keep + a) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_7 : cost_for_prime_entail_wit_5_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hkeep : keep <= Zlength values * a + 2 * (Zlength values * b)).
  { match goal with
    | HS : CostForPrimeState values a b p i keep cutFresh cutAfterKeep after,
      Hne : keep <> 4611686018427387904 |- _ =>
        pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) HS)
          as [Hbound _]; apply Hbound; exact Hne
    end. }
  assert (Hsum : keep + a <= 4611686018427387904) by nia.
  replace (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)) with (keep + a) by (symmetry; apply Z.max_l; lia).
  replace (Z.min (cutAfterKeep + a) (keep + a)) with (keep + a) by (symmetry; apply Z.min_r; lia).
  replace (Z.min 4611686018427387904 (keep + a)) with (keep + a) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_8 : cost_for_prime_entail_wit_5_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hmax : 4611686018427387904 <= Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)).
  { pose proof (Z.le_max_r (keep + a) (4611686018427387904 - i * 4611686018427387904)); lia. }
  assert (Hinner : 4611686018427387904 <= Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904))).
  { apply Z.min_glb; [lia | exact Hmax]. }
  replace (Z.min 4611686018427387904 (Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_5_9 : cost_for_prime_entail_wit_5_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hmax : 4611686018427387904 <= Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)).
  { pose proof (Z.le_max_l (keep + a) (4611686018427387904 - i * 4611686018427387904)); lia. }
  assert (Hinner : 4611686018427387904 <= Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904))).
  { apply Z.min_glb; [lia | exact Hmax]. }
  replace (Z.min 4611686018427387904 (Z.min (cutAfterKeep + a) (Z.max (keep + a) (4611686018427387904 - i * 4611686018427387904)))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_6_1 : cost_for_prime_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (Z.min cutFresh cutAfterKeep) with cutFresh
    by (symmetry; apply Z.min_l; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_6_2 : cost_for_prime_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (Z.min cutFresh cutAfterKeep) with cutAfterKeep
    by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_1 : cost_for_prime_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hcost : 0 <= cost <= b).
  { match goal with
    | Heq : cost = ElemCost b p v,
      Hne : cost <> 4611686018427387904 |- _ =>
        rewrite Heq; apply elemcost_bound__cfp_step_09; [lia |];
        rewrite <- Heq; exact Hne
    end. }
  assert (Hafter : after <= Zlength values * a + 2 * (Zlength values * b)).
  { pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                  cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH31)
      as [_ [_ [_ Hafter]]].
    apply Hafter; exact PreH2. }
  assert (Hsum : after + cost <= 4611686018427387904) by nia.
  replace (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)) with (after + cost) by (symmetry; apply Z.min_r; lia).
  replace (Z.min 4611686018427387904 (after + cost)) with (after + cost) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_2 : cost_for_prime_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  replace (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)) with (after + cost) by (symmetry; apply Z.min_r; lia).
  replace (Z.min 4611686018427387904 (after + cost)) with (after + cost) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_3 : cost_for_prime_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hinner : 4611686018427387904 <= Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)).
  { apply Z.min_glb; lia. }
  replace (Z.min 4611686018427387904 (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_4 : cost_for_prime_entail_wit_7_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hcost : 0 <= cost <= b).
  { match goal with
    | Heq : cost = ElemCost b p v,
      Hne : cost <> 4611686018427387904 |- _ =>
        rewrite Heq; apply elemcost_bound__cfp_step_09; [lia |];
        rewrite <- Heq; exact Hne
    end. }
  assert (Hbest : Z.min cutFresh cutAfterKeep <=
                   Zlength values * a + 2 * (Zlength values * b)).
  { match goal with
    | HS : CostForPrimeState values a b p i keep cutFresh cutAfterKeep after,
      Hne : Z.min cutFresh cutAfterKeep <> 4611686018427387904 |- _ =>
        pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) HS)
          as [_ [Hcf [Hcak _]]];
        destruct (Z.min_spec cutFresh cutAfterKeep) as [[_ Hmin] | [_ Hmin]];
          rewrite Hmin in *; [apply Hcf | apply Hcak]; exact Hne
    end. }
  assert (Hsum : Z.min cutFresh cutAfterKeep + cost <= 4611686018427387904) by nia.
  pose proof (Z.le_min_l cutFresh cutAfterKeep) as HbestUpper.
  replace (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)) with (Z.min cutFresh cutAfterKeep + cost) by (symmetry; apply Z.min_l; lia).
  replace (Z.min 4611686018427387904 (Z.min cutFresh cutAfterKeep + cost)) with (Z.min cutFresh cutAfterKeep + cost) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_5 : cost_for_prime_entail_wit_7_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hcost : 0 <= cost <= b).
  { match goal with
    | Heq : cost = ElemCost b p v,
      Hne : cost <> 4611686018427387904 |- _ =>
        rewrite Heq; apply elemcost_bound__cfp_step_09; [lia |];
        rewrite <- Heq; exact Hne
    end. }
  assert (Hbest : Z.min cutFresh cutAfterKeep <=
                   Zlength values * a + 2 * (Zlength values * b)).
  { match goal with
    | HS : CostForPrimeState values a b p i keep cutFresh cutAfterKeep after,
      Hne : Z.min cutFresh cutAfterKeep <> 4611686018427387904 |- _ =>
        pose proof (cfp_state_finite_bound__cfp_step_05 values a b p i keep
                      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) HS)
          as [_ [Hcf [Hcak _]]];
        destruct (Z.min_spec cutFresh cutAfterKeep) as [[_ Hmin] | [_ Hmin]];
          rewrite Hmin in *; [apply Hcf | apply Hcak]; exact Hne
    end. }
  assert (Hsum : Z.min cutFresh cutAfterKeep + cost <= 4611686018427387904) by nia.
  replace (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)) with (Z.min cutFresh cutAfterKeep + cost) by (symmetry; apply Z.min_l; lia).
  replace (Z.min 4611686018427387904 (Z.min cutFresh cutAfterKeep + cost)) with (Z.min cutFresh cutAfterKeep + cost) by (symmetry; apply Z.min_r; lia).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_6 : cost_for_prime_entail_wit_7_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hinner : 4611686018427387904 <= Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)).
  { apply Z.min_glb; lia. }
  replace (Z.min 4611686018427387904 (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_7_7 : cost_for_prime_entail_wit_7_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  assert (Hbest0 : 0 <= Z.min cutFresh cutAfterKeep) by (apply Z.min_glb; lia).
  assert (Hinner : 4611686018427387904 <= Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost)).
  { apply Z.min_glb; lia. }
  replace (Z.min 4611686018427387904 (Z.min (Z.min cutFresh cutAfterKeep + cost) (after + cost))) with 4611686018427387904 by (symmetry; apply Z.min_l; exact Hinner).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_1 : cost_for_prime_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (Z.shiftl 1 62) with 4611686018427387904 in *.
  subst v.
  destruct (Z.eq_dec i 0) as [-> | Hi].
  - eapply (cfp_state_step__cfp_step_04 values a b p 0 keep cutFresh
              cutAfterKeep after cost cutAfterKeep
              (Z.min cutFresh (Z.min cutAfterKeep after)));
      try eassumption; unfold INF in *; try lia;
      repeat match goal with
      | |- context [Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->] | [? ->]]
      | |- context [Z.max ?x ?y] => destruct (Z.max_spec x y) as [[? ->] | [? ->]]
      end; lia.
  - eapply (cfp_state_step__cfp_step_04 values a b p i keep cutFresh
              cutAfterKeep after cost (Z.min keep cutAfterKeep)
              (Z.min cutFresh (Z.min cutAfterKeep after)));
      try eassumption; unfold INF in *; try lia;
      repeat match goal with
      | |- context [Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->] | [? ->]]
      | |- context [Z.max ?x ?y] => destruct (Z.max_spec x y) as [[? ->] | [? ->]]
      end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_2 : cost_for_prime_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_3 : cost_for_prime_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_4 : cost_for_prime_entail_wit_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_5 : cost_for_prime_entail_wit_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_6 : cost_for_prime_entail_wit_8_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_7 : cost_for_prime_entail_wit_8_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_8 : cost_for_prime_entail_wit_8_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_8_split_goal_9 : cost_for_prime_entail_wit_8_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.shiftl 1 62) with 4611686018427387904 in *.
  all: repeat match goal with
  | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->] | [? ->]]
  | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->] | [? ->]]
  end; lia.
Qed.



















Lemma proof_of_cost_for_prime_entail_wit_8 : cost_for_prime_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_3.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_4.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_5.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_6.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_7.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_8.
  - Goal_apply proof_of_cost_for_prime_entail_wit_8_split_goal_9.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_9_1 : cost_for_prime_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold INF in *.
  assert (Hout : CostForPrime values a b p cutAfterKeep).
  { pose proof (cost_for_prime_exit__cfp_exit_min values a b p i keep
      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH23) as HE.
    replace (Z.min keep (Z.min cutAfterKeep after)) with cutAfterKeep in HE.
    - exact HE.
    - repeat match goal with
      | |- context [Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->] | [? ->]]
      end; lia. }
  assert (Hbound : cutAfterKeep <= 2000000000000000).
  { pose proof (cost_for_prime_bound__cfp_exit_min values a b p cutAfterKeep
      ltac:(lia) ltac:(lia) ltac:(lia) Hout ltac:(unfold INF; lia)) as HB.
    lia. }
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_9_2 : cost_for_prime_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold INF in *.
  assert (Hout : CostForPrime values a b p cutAfterKeep).
  { pose proof (cost_for_prime_exit__cfp_exit_min values a b p i keep
      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH23) as HE.
    replace (Z.min keep (Z.min cutAfterKeep after)) with cutAfterKeep in HE.
    - exact HE.
    - repeat match goal with
      | |- context [Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->] | [? ->]]
      end; lia. }
  assert (Hbound : cutAfterKeep <= 2000000000000000).
  { pose proof (cost_for_prime_bound__cfp_exit_min values a b p cutAfterKeep
      ltac:(lia) ltac:(lia) ltac:(lia) Hout ltac:(unfold INF; lia)) as HB.
    lia. }
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_9_3 : cost_for_prime_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold INF in *.
  assert (Hout : CostForPrime values a b p after).
  { pose proof (cost_for_prime_exit__cfp_exit_min values a b p i keep
      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH23) as HE.
    replace (Z.min keep (Z.min cutAfterKeep after)) with after in HE.
    - exact HE.
    - repeat match goal with
      | |- context [Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->] | [? ->]]
      end; lia. }
  assert (Hbound : after <= 2000000000000000).
  { pose proof (cost_for_prime_bound__cfp_exit_min values a b p after
      ltac:(lia) ltac:(lia) ltac:(lia) Hout ltac:(unfold INF; lia)) as HB.
    lia. }
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_cost_for_prime_entail_wit_9_4 : cost_for_prime_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold INF in *.
  assert (Hout : CostForPrime values a b p keep).
  { pose proof (cost_for_prime_exit__cfp_exit_min values a b p i keep
      cutFresh cutAfterKeep after ltac:(lia) ltac:(lia) PreH23) as HE.
    replace (Z.min keep (Z.min cutAfterKeep after)) with keep in HE.
    - exact HE.
    - repeat match goal with
      | |- context [Z.min ?x ?y] => destruct (Z.min_spec x y) as [[? ->] | [? ->]]
      end; lia. }
  destruct (Z.eq_dec keep INF) as [Heq | Hne].
  - Left. split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; auto; unfold INF in *; try lia.
  - Right.
  assert (Hbound : keep <= 2000000000000000).
  { pose proof (cost_for_prime_bound__cfp_exit_min values a b p keep
      ltac:(lia) ltac:(lia) ltac:(lia) Hout Hne) as HB.
    lia. }
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.
