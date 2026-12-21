From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2312 Require Import equation_fast_c_program equation_fast_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2312 Require Import equation_fast_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2312.equation_fast_lib.
Local Open Scope sac.

Lemma proof_of_equation_mod_safety_wit_5_split_goal_1 : equation_mod_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_5_split_goal_2 : equation_mod_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_5 : equation_mod_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_equation_mod_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_equation_mod_safety_wit_7_split_goal_1 : equation_mod_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_7_split_goal_2 : equation_mod_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_7 : equation_mod_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_equation_mod_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_equation_mod_safety_wit_8_split_goal_1 : equation_mod_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_8_split_goal_2 : equation_mod_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_8 : equation_mod_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_equation_mod_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_equation_mod_safety_wit_10_split_goal_1 : equation_mod_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_10_split_goal_2 : equation_mod_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_10 : equation_mod_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_equation_mod_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_equation_mod_safety_wit_16_split_goal_1 : equation_mod_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_16_split_goal_2 : equation_mod_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-1) PreH4 ltac:(lia)) as Hdi1.
  pose proof (object_digit_bounds__addition_safety ds len sgn v (i-2) PreH4 ltac:(lia)) as Hdi2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_16 : equation_mod_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_equation_mod_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_equation_mod_safety_wit_23_split_goal_1 : equation_mod_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_23_split_goal_2 : equation_mod_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety ds len sgn v i PreH4 ltac:(lia)) as Hdi.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_mod_safety_wit_23 : equation_mod_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_equation_mod_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_equation_mod_entail_wit_1_split_goal_1 : equation_mod_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [Z.rem ?a ?p] => assert (Ha : 0 <= a) by (eapply suffix_nonneg__modular_digit; eauto; lia); pose proof (Z.mod_pos_bound a p ltac:(lia)); rewrite Z.rem_mod_nonneg by lia end. lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_1_split_goal_2 : equation_mod_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [Z.rem ?a ?p] => assert (Ha : 0 <= a) by (eapply suffix_nonneg__modular_digit; eauto; lia); pose proof (Z.mod_pos_bound a p ltac:(lia)); rewrite Z.rem_mod_nonneg by lia end. lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_1_split_goal_3 : equation_mod_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (len-1+1) with len by lia.
  rewrite Zsublist_nil by lia. cbn [decimal_value]. rewrite Z.rem_0_l by lia. reflexivity.
Qed.

Lemma proof_of_equation_mod_entail_wit_1_split_goal_4 : equation_mod_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (len-1+1) with len by lia.
  rewrite Zsublist_nil by lia. cbn [decimal_value]. rewrite Z.rem_0_l by lia. reflexivity.
Qed.

Lemma proof_of_equation_mod_entail_wit_1_split_goal_5 : equation_mod_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (len-1+1) with len by lia.
  rewrite Zsublist_nil by lia. cbn [decimal_value]. rewrite Z.rem_0_l by lia. reflexivity.
Qed.

Lemma proof_of_equation_mod_entail_wit_1 : equation_mod_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_equation_mod_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_equation_mod_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_equation_mod_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_equation_mod_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_equation_mod_entail_wit_2_split_goal_1 : equation_mod_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [Z.rem ?a ?p] => assert (Ha : 0 <= a) by (eapply suffix_nonneg__modular_digit; eauto; lia); pose proof (Z.mod_pos_bound a p ltac:(lia)); rewrite Z.rem_mod_nonneg by lia end. lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_2_split_goal_2 : equation_mod_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [Z.rem ?a ?p] => assert (Ha : 0 <= a) by (eapply suffix_nonneg__modular_digit; eauto; lia); pose proof (Z.mod_pos_bound a p ltac:(lia)); rewrite Z.rem_mod_nonneg by lia end. lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_2_split_goal_3 : equation_mod_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i-3+1) with (i-2) by lia.
  eapply three_digit_scan__decimal_mod; eauto; lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_2_split_goal_4 : equation_mod_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i-3+1) with (i-2) by lia.
  eapply three_digit_scan__decimal_mod; eauto; lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_2_split_goal_5 : equation_mod_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i-3+1) with (i-2) by lia.
  eapply three_digit_scan__decimal_mod; eauto; lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_2 : equation_mod_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_equation_mod_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_equation_mod_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_equation_mod_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_equation_mod_entail_wit_2_split_goal_5.
Qed.

Lemma proof_of_equation_mod_entail_wit_4_split_goal_1 : equation_mod_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [Z.rem ?a ?p] => assert (Ha : 0 <= a) by (eapply suffix_nonneg__modular_digit; eauto; lia); pose proof (Z.mod_pos_bound a p ltac:(lia)); rewrite Z.rem_mod_nonneg by lia end. lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_4_split_goal_2 : equation_mod_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [Z.rem ?a ?p] => assert (Ha : 0 <= a) by (eapply suffix_nonneg__modular_digit; eauto; lia); pose proof (Z.mod_pos_bound a p ltac:(lia)); rewrite Z.rem_mod_nonneg by lia end. lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_4_split_goal_3 : equation_mod_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i-1+1) with i by lia.
  eapply rem_step__modular_digit; eauto; lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_4_split_goal_4 : equation_mod_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i-1+1) with i by lia.
  eapply rem_step__modular_digit; eauto; lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_4_split_goal_5 : equation_mod_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i-1+1) with i by lia.
  eapply rem_step__modular_digit; eauto; lia.
Qed.

Lemma proof_of_equation_mod_entail_wit_4 : equation_mod_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_equation_mod_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_equation_mod_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_equation_mod_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_equation_mod_entail_wit_4_split_goal_5.
Qed.

Lemma proof_of_equation_mod_return_wit_1_split_goal_1 : equation_mod_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i. cbn in *. assumption.
Qed.

Lemma proof_of_equation_mod_return_wit_1 : equation_mod_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_mod_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_prime_entail_wit_1_split_goal_1 : equation_prime_entail_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_equation_prime_entail_wit_1 : equation_prime_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_prime_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_prime_entail_wit_2_split_goal_1 : equation_prime_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct H as [[Hk Hkd] Hodd].
  destruct (Z_lt_ge_dec k d) as [Hlt|Hge].
  - apply PreH9. repeat split; assumption.
  - destruct (Z.eq_dec k d) as [Heq|Hneq].
    + subst k. exact PreH1.
    + assert (k = d + 1) by lia. subst k.
      rewrite Z.rem_mod_nonneg in PreH8, Hodd by lia.
      rewrite Z.add_mod in Hodd by lia. rewrite PreH8 in Hodd.
      vm_compute in Hodd. discriminate.
Qed.

Lemma proof_of_equation_prime_entail_wit_2_split_goal_2 : equation_prime_entail_wit_2_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia).
 rewrite Z.rem_mod_nonneg in PreH8 |- * by lia.
 rewrite Z.add_mod by lia.
 rewrite Z.mod_same, Z.add_0_r, Z.mod_mod by lia. assumption.
Qed.

Lemma proof_of_equation_prime_entail_wit_2 : equation_prime_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_prime_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_equation_prime_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_equation_prime_return_wit_1_split_goal_1 : equation_prime_return_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia).
 split; [intro He|intro Hprime; reflexivity].
 eapply (odd_trial_prime__trial_division p d); try lia.
 - rewrite Z.rem_mod_nonneg in PreH4 by lia. exact PreH4.
 - intros k Hk Hko Hzero. apply (PreH8 k).
   + split; [exact Hk|rewrite Z.rem_mod_nonneg by lia; exact Hko].
   + rewrite Z.rem_mod_nonneg by lia. exact Hzero.
Qed.

Lemma proof_of_equation_prime_return_wit_1 : equation_prime_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_prime_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_prime_return_wit_2_split_goal_1 : equation_prime_return_wit_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia).
 split; [intro He; discriminate|intro Hprime].
 exfalso. eapply (proper_divisor_not_prime__trial_division p d); try eassumption.
 rewrite Z.rem_mod_nonneg in PreH1 by lia. exact PreH1.
Qed.

Lemma proof_of_equation_prime_return_wit_2 : equation_prime_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_prime_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_equation_modulus_entail_wit_1 : equation_modulus_entail_wit_1.
Proof.
  LLM_pre_process ltac:(assumption).
  destruct (available_prime__prime_witness
    (EquationObjectValue sgn (sublist 0 len ds)) ltac:(split; assumption))
    as [q [Hbounds [Hprime [Hodd Hnonzero]]]].
  assert (Hodd_rem : Z.rem q 2 = 1).
  { rewrite Z.rem_mod_nonneg; [exact Hodd|clear - Hbounds; lia|vm_compute; congruence]. }
  assert (Hnonzero_rem : Z.rem (EquationObjectValue sgn (sublist 0 len ds)) q <> 0).
  { intro Hzero. apply Hnonzero.
    apply (proj1 (Z.rem_mod_eq_0 _ q ltac:(clear - Hbounds; lia))). exact Hzero. }
  Exists first q.
  split_pure_spatial.
  - sepcon_right_assoc; cancel.
  - split_pures; dump_pre_spatial;
      first [assumption | reflexivity | (clear - Hbounds PreH2; lia)].
Qed.

Lemma proof_of_equation_modulus_entail_wit_2_1 : equation_modulus_entail_wit_2_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hne : p <> q).
 { intro E. subst q. apply PreH24.
   unfold EquationObjectValue.
   apply rem_zero_product__modulus_progress;
   [clear - PreH9 PreH17; lia | clear - PreH1 PreH4; lia]. }
 assert (Hgap : p+2 <= q).
 { apply odd_gap__modulus_progress; [clear - Hne PreH25; lia | exact PreH19 | exact PreH23]. }
 assert (Hodd : Z.rem (p+2) 2 = 1).
 { apply odd_next__modulus_progress; [clear - PreH9 PreH17; lia | exact PreH19]. }
 Exists (p+2) q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; try assumption;
   try (clear - PreH9 PreH17; lia); try (clear - Hgap PreH21; lia).
Qed.

Lemma proof_of_equation_modulus_entail_wit_2_2 : equation_modulus_entail_wit_2_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hne : p <> q).
 { intro E. subst q. apply (proj2 PreH4) in PreH18. congruence. }
 assert (Hgap : p+2 <= q).
 { apply odd_gap__modulus_progress; [clear - Hne PreH21; lia | exact PreH15 | exact PreH19]. }
 assert (Hodd : Z.rem (p+2) 2 = 1).
 { apply odd_next__modulus_progress; [clear - PreH5 PreH13; lia | exact PreH15]. }
 Exists (p+2) q.
 split_pure_spatial.
 - repeat progress cancel.
 - split_pures; dump_pre_spatial; try assumption;
   try (clear - PreH5 PreH13; lia); try (clear - Hgap PreH17; lia).
Qed.

Lemma proof_of_equation_modulus_return_wit_1_split_goal_1 : equation_modulus_return_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 eapply object_nonzero_residue__modulus_progress;
 [exact PreH14 | exact PreH15 | clear - PreH9 PreH17; lia | clear - PreH1 PreH4; lia].
Qed.

Lemma proof_of_equation_modulus_return_wit_1 : equation_modulus_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_modulus_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_compare_entail_wit_1_split_goal_1 : equation_compare_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_compare_entail_wit_1 : equation_compare_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_compare_entail_wit_2_split_goal_1 : equation_compare_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec j i) as [Heq|Hneq].
  - subst j. lia.
  - apply PreH15; lia.
Qed.

Lemma proof_of_equation_compare_entail_wit_2 : equation_compare_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_equation_compare_return_wit_1_split_goal_1 : equation_compare_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs av = Z.abs bv).
  { eapply (object_equal_active__comparison_loop aa bb a_len asign bsign av bv).
    - exact PreH9.
    - rewrite PreH2. exact PreH10.
    - intros j Hj. apply PreH11. lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_1_split_goal_2 : equation_compare_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs av = Z.abs bv).
  { eapply (object_equal_active__comparison_loop aa bb a_len asign bsign av bv).
    - exact PreH9.
    - rewrite PreH2. exact PreH10.
    - intros j Hj. apply PreH11. lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_1_split_goal_3 : equation_compare_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs av = Z.abs bv).
  { eapply (object_equal_active__comparison_loop aa bb a_len asign bsign av bv).
    - exact PreH9.
    - rewrite PreH2. exact PreH10.
    - intros j Hj. apply PreH11. lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_1 : equation_compare_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_return_wit_1_split_goal_1.
  - Goal_apply proof_of_equation_compare_return_wit_1_split_goal_2.
  - Goal_apply proof_of_equation_compare_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_equation_compare_return_wit_2_split_goal_1 : equation_compare_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs av < Z.abs bv).
  { eapply (object_lex_active__comparison_loop aa bb a_len asign bsign av bv i).
    - exact PreH11.
    - rewrite PreH4. exact PreH12.
    - lia.
    - exact PreH13.
    - exact PreH1. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_2_split_goal_2 : equation_compare_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs av < Z.abs bv).
  { eapply (object_lex_active__comparison_loop aa bb a_len asign bsign av bv i).
    - exact PreH11.
    - rewrite PreH4. exact PreH12.
    - lia.
    - exact PreH13.
    - exact PreH1. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_2_split_goal_3 : equation_compare_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs av < Z.abs bv).
  { eapply (object_lex_active__comparison_loop aa bb a_len asign bsign av bv i).
    - exact PreH11.
    - rewrite PreH4. exact PreH12.
    - lia.
    - exact PreH13.
    - exact PreH1. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_2 : equation_compare_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_return_wit_2_split_goal_1.
  - Goal_apply proof_of_equation_compare_return_wit_2_split_goal_2.
  - Goal_apply proof_of_equation_compare_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_equation_compare_return_wit_3_split_goal_1 : equation_compare_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs bv < Z.abs av).
  { eapply (object_lex_active__comparison_loop bb aa a_len bsign asign bv av i).
    - rewrite PreH3. exact PreH11.
    - exact PreH10.
    - lia.
    - intros j Hj. symmetry. apply PreH12. exact Hj.
    - lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_3_split_goal_2 : equation_compare_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs bv < Z.abs av).
  { eapply (object_lex_active__comparison_loop bb aa a_len bsign asign bv av i).
    - rewrite PreH3. exact PreH11.
    - exact PreH10.
    - lia.
    - intros j Hj. symmetry. apply PreH12. exact Hj.
    - lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_3_split_goal_3 : equation_compare_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs bv < Z.abs av).
  { eapply (object_lex_active__comparison_loop bb aa a_len bsign asign bv av i).
    - rewrite PreH3. exact PreH11.
    - exact PreH10.
    - lia.
    - intros j Hj. symmetry. apply PreH12. exact Hj.
    - lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_3 : equation_compare_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_return_wit_3_split_goal_1.
  - Goal_apply proof_of_equation_compare_return_wit_3_split_goal_2.
  - Goal_apply proof_of_equation_compare_return_wit_3_split_goal_3.
Qed.

Lemma proof_of_equation_compare_return_wit_4_split_goal_1 : equation_compare_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_length_order__comparison_length aa bb a_len b_len asign bsign av bv PreH7 PreH8 PreH1) as Habs.
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_4_split_goal_2 : equation_compare_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_length_order__comparison_length aa bb a_len b_len asign bsign av bv PreH7 PreH8 PreH1) as Habs.
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_4_split_goal_3 : equation_compare_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_length_order__comparison_length aa bb a_len b_len asign bsign av bv PreH7 PreH8 PreH1) as Habs.
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_4 : equation_compare_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_return_wit_4_split_goal_1.
  - Goal_apply proof_of_equation_compare_return_wit_4_split_goal_2.
  - Goal_apply proof_of_equation_compare_return_wit_4_split_goal_3.
Qed.

Lemma proof_of_equation_compare_return_wit_5_split_goal_1 : equation_compare_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs bv < Z.abs av).
  { eapply (object_length_order__comparison_length bb aa b_len a_len bsign asign bv av); eauto; lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_5_split_goal_2 : equation_compare_return_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs bv < Z.abs av).
  { eapply (object_length_order__comparison_length bb aa b_len a_len bsign asign bv av); eauto; lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_5_split_goal_3 : equation_compare_return_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Habs : Z.abs bv < Z.abs av).
  { eapply (object_length_order__comparison_length bb aa b_len a_len bsign asign bv av); eauto; lia. }
  lia.
Qed.

Lemma proof_of_equation_compare_return_wit_5 : equation_compare_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_compare_return_wit_5_split_goal_1.
  - Goal_apply proof_of_equation_compare_return_wit_5_split_goal_2.
  - Goal_apply proof_of_equation_compare_return_wit_5_split_goal_3.
Qed.

Lemma proof_of_equation_exact_safety_wit_34_split_goal_1 : equation_exact_safety_wit_34_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety bds blen asign (Znth degree cs 0) i PreH17 ltac:(lia)) as Hb.
  pose proof (object_digit_bounds__addition_safety old alen asign (EquationSuffix cs degree n x * x) i PreH28 ltac:(lia)) as Ho.
  assert (E : Znth i a 0 = Znth i old 0) by (apply PreH30; lia).
  try dump_pre_spatial.
  rewrite E.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_34_split_goal_2 : equation_exact_safety_wit_34_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety bds blen asign (Znth degree cs 0) i PreH17 ltac:(lia)) as Hb.
  pose proof (object_digit_bounds__addition_safety old alen asign (EquationSuffix cs degree n x * x) i PreH28 ltac:(lia)) as Ho.
  assert (E : Znth i a 0 = Znth i old 0) by (apply PreH30; lia).
  try dump_pre_spatial.
  rewrite E.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_34 : equation_exact_safety_wit_34.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_34_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_34_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_35_split_goal_1 : equation_exact_safety_wit_35_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety bds blen asign (Znth degree cs 0) i PreH17 ltac:(lia)) as Hb.
  pose proof (object_digit_bounds__addition_safety old alen asign (EquationSuffix cs degree n x * x) i PreH28 ltac:(lia)) as Ho.
  assert (E : Znth i a 0 = Znth i old 0) by (apply PreH30; lia).
  try dump_pre_spatial.
  rewrite E.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_35_split_goal_2 : equation_exact_safety_wit_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety bds blen asign (Znth degree cs 0) i PreH17 ltac:(lia)) as Hb.
  pose proof (object_digit_bounds__addition_safety old alen asign (EquationSuffix cs degree n x * x) i PreH28 ltac:(lia)) as Ho.
  assert (E : Znth i a 0 = Znth i old 0) by (apply PreH30; lia).
  try dump_pre_spatial.
  rewrite E.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_35 : equation_exact_safety_wit_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_35_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_35_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_36_split_goal_1 : equation_exact_safety_wit_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety bds blen asign (Znth degree cs 0) i PreH17 ltac:(lia)) as Hb.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_36_split_goal_2 : equation_exact_safety_wit_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety bds blen asign (Znth degree cs 0) i PreH17 ltac:(lia)) as Hb.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_36 : equation_exact_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_38_split_goal_1 : equation_exact_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety old alen asign (EquationSuffix cs degree n x * x) i PreH28 ltac:(lia)) as Ho.
  assert (E : Znth i a 0 = Znth i old 0) by (apply PreH30; lia).
  try dump_pre_spatial.
  rewrite E.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_38_split_goal_2 : equation_exact_safety_wit_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (object_digit_bounds__addition_safety old alen asign (EquationSuffix cs degree n x * x) i PreH28 ltac:(lia)) as Ho.
  assert (E : Znth i a 0 = Znth i old 0) by (apply PreH30; lia).
  try dump_pre_spatial.
  rewrite E.
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_38 : equation_exact_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_38_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_38_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_73_split_goal_1 : equation_exact_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  pose proof (object_digit_bounds__modular_digit bds blen bsign _ i PreH16 ltac:(lia)) as Hb.
  rewrite (PreH33 i ltac:(lia)).
  change (Znth i old 0 - Znth i bds 0 - borrow <= 2147483647).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_73_split_goal_2 : equation_exact_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  pose proof (object_digit_bounds__modular_digit bds blen bsign _ i PreH16 ltac:(lia)) as Hb.
  rewrite (PreH33 i ltac:(lia)).
  change (-2147483648 <= Znth i old 0 - Znth i bds 0 - borrow).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_73 : equation_exact_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_74_split_goal_1 : equation_exact_safety_wit_74_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  pose proof (object_digit_bounds__modular_digit bds blen bsign _ i PreH16 ltac:(lia)) as Hb.
  rewrite (PreH33 i ltac:(lia)).
  change (Znth i old 0 - Znth i bds 0 <= 2147483647).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_74_split_goal_2 : equation_exact_safety_wit_74_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  pose proof (object_digit_bounds__modular_digit bds blen bsign _ i PreH16 ltac:(lia)) as Hb.
  rewrite (PreH33 i ltac:(lia)).
  change (-2147483648 <= Znth i old 0 - Znth i bds 0).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_74 : equation_exact_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_75_split_goal_1 : equation_exact_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  rewrite (PreH33 i ltac:(lia)).
  change (Znth i old 0 - 0 - borrow <= 2147483647).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_75_split_goal_2 : equation_exact_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  rewrite (PreH33 i ltac:(lia)).
  change (-2147483648 <= Znth i old 0 - 0 - borrow).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_75 : equation_exact_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_76_split_goal_1 : equation_exact_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  rewrite (PreH33 i ltac:(lia)).
  change (Znth i old 0 - 0 <= 2147483647).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_76_split_goal_2 : equation_exact_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (object_digit_bounds__modular_digit old alen asign _ i PreH30 ltac:(lia)) as Ha.
  rewrite (PreH33 i ltac:(lia)).
  change (-2147483648 <= Znth i old 0 - 0).
  lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_76 : equation_exact_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_96_split_goal_1 : equation_exact_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  pose proof (object_digit_bounds__subtraction_coeff_safety old alen asign _ i PreH30 ltac:(lia)) as HA.
  pose proof (PreH33 i ltac:(lia)) as HE.
  dump_pre_spatial. rewrite HE. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_96_split_goal_2 : equation_exact_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  pose proof (object_digit_bounds__subtraction_coeff_safety old alen asign _ i PreH30 ltac:(lia)) as HA.
  pose proof (PreH33 i ltac:(lia)) as HE.
  dump_pre_spatial. rewrite HE. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_96 : equation_exact_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_96_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_96_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_97_split_goal_1 : equation_exact_safety_wit_97_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  pose proof (object_digit_bounds__subtraction_coeff_safety old alen asign _ i PreH30 ltac:(lia)) as HA.
  pose proof (PreH33 i ltac:(lia)) as HE.
  dump_pre_spatial. rewrite HE. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_97_split_goal_2 : equation_exact_safety_wit_97_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  pose proof (object_digit_bounds__subtraction_coeff_safety old alen asign _ i PreH30 ltac:(lia)) as HA.
  pose proof (PreH33 i ltac:(lia)) as HE.
  dump_pre_spatial. rewrite HE. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_97 : equation_exact_safety_wit_97.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_97_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_97_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_98_split_goal_1 : equation_exact_safety_wit_98_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_98_split_goal_2 : equation_exact_safety_wit_98_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_98 : equation_exact_safety_wit_98.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_98_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_98_split_goal_2.
Qed.

Lemma proof_of_equation_exact_safety_wit_99_split_goal_1 : equation_exact_safety_wit_99_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_99_split_goal_2 : equation_exact_safety_wit_99_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_digit_bounds__subtraction_coeff_safety bds blen bsign _ i PreH16 ltac:(lia)) as HB.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_equation_exact_safety_wit_99 : equation_exact_safety_wit_99.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_safety_wit_99_split_goal_1.
  - Goal_apply proof_of_equation_exact_safety_wit_99_split_goal_2.
Qed.

Lemma proof_of_equation_exact_entail_wit_1_split_goal_1 : equation_exact_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hz : EquationSuffix cs n n x = 0).
  { unfold EquationSuffix. apply sum_Z_range_empty. lia. }
  rewrite Hz.
  apply signed_object__exact_control; try lia.
  - apply decimal_zero_digit__exact_initial_and_final. lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_1 : equation_exact_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_exact_entail_wit_2 : equation_exact_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros_p Hlen.
  assert (Hd : forall j, 0 <= j < alen -> 0 <= Znth j a 0 <= 9).
  { intros. eapply object_digit_bounds__modular_digit; eauto. }
  Exists a a alen asign degree 0 0.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite !Zsublist_nil by lia. simpl. ring.
Qed.

Lemma proof_of_equation_exact_entail_wit_3 : equation_exact_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 (replace_Znth i (Z.rem (Znth i a 0*x+carry) 10) a)).
  Intros_p Hlen.
  assert (Ha : Zlength a = 10610) by (rewrite Zlength_replace_Znth in Hlen; exact Hlen).
  pose proof (multiplication_prefix_step__multiplication_step a old i alen x carry ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH20 PreH19 PreH18) as Hstep.
  cbn zeta in Hstep.
  destruct Hstep as [Hcarry [Hvalue [Hsuffix Hdigits]]].
  Exists (replace_Znth i (Z.rem (Znth i a 0*x+carry) 10) a) old alen asign degree (i+1) (Z.quot (Znth i a 0*x+carry) 10).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_1 : equation_exact_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=alen) by lia. subst i.
  pose proof (carry_entry__multiplication_carry a old alen asign
    (EquationSuffix cs degree n x) x carry
    PreH1 PreH13 ltac:(lia) PreH5 PreH16 PreH18 PreH21 PreH19)
    as [HP [HZ [HR [HE HS]]]].
  intuition lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_2 : equation_exact_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=alen) by lia. subst i.
  pose proof (carry_entry__multiplication_carry a old alen asign
    (EquationSuffix cs degree n x) x carry
    PreH1 PreH13 ltac:(lia) PreH5 PreH16 PreH18 PreH21 PreH19)
    as [HP [HZ [HR [HE HS]]]].
  intuition lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_3 : equation_exact_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=alen) by lia. subst i.
  pose proof (carry_entry__multiplication_carry a old alen asign
    (EquationSuffix cs degree n x) x carry
    PreH1 PreH13 ltac:(lia) PreH5 PreH16 PreH18 PreH21 PreH19)
    as [HP [HZ [HR [HE HS]]]].
  intuition lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_4 : equation_exact_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=alen) by lia. subst i.
  pose proof (carry_entry__multiplication_carry a old alen asign
    (EquationSuffix cs degree n x) x carry
    PreH1 PreH13 ltac:(lia) PreH5 PreH16 PreH18 PreH21 PreH19)
    as [HP [HZ [HR [HE HS]]]].
  intuition lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_5 : equation_exact_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (alen-i) with 0 by lia; cbn; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_6 : equation_exact_entail_wit_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=alen) by lia. subst i.
  pose proof (carry_entry__multiplication_carry a old alen asign
    (EquationSuffix cs degree n x) x carry
    PreH1 PreH13 ltac:(lia) PreH5 PreH16 PreH18 PreH21 PreH19)
    as [HP [HZ [HR [HE HS]]]].
  intuition lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4_split_goal_7 : equation_exact_entail_wit_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=alen) by lia. subst i.
  pose proof (carry_entry__multiplication_carry a old alen asign
    (EquationSuffix cs degree n x) x carry
    PreH1 PreH13 ltac:(lia) PreH5 PreH16 PreH18 PreH21 PreH19)
    as [HP [HZ [HR [HE HS]]]].
  intuition lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_4 : equation_exact_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_5.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_6.
  - Goal_apply proof_of_equation_exact_entail_wit_4_split_goal_7.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_1 : equation_exact_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HL : Zlength a=10610) by (rewrite Zlength_replace_Znth in PreH1; exact PreH1).
  pose proof (carry_append__multiplication_carry a alen carry HL ltac:(lia) ltac:(lia) PreH21) as HE.
  specialize (PreH25 H). lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_2 : equation_exact_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply carry_final__multiplication_carry; eauto; try lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_3 : equation_exact_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HL : Zlength a=10610) by (rewrite Zlength_replace_Znth in PreH1; exact PreH1).
  pose proof (carry_append__multiplication_carry a alen carry HL ltac:(lia) ltac:(lia) PreH21) as HE.
  nia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_4 : equation_exact_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH1.
  destruct (Z.eq_dec j alen) as [Heq|Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia.
    rewrite Z.rem_mod_nonneg by lia.
    pose proof (Z.mod_pos_bound carry 10 ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH21; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_5 : equation_exact_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  replace (alen+1-i) with ((alen-i)+1) by lia.
  rewrite Z.pow_add_r by lia.
  pose proof (Z.div_mod carry 10 ltac:(lia)).
  pose proof (Z.mod_pos_bound carry 10 ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 10 (alen-i) ltac:(lia) ltac:(lia)). cbn. nia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_6 : equation_exact_entail_wit_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: pose proof (Z.div_le_upper_bound carry 10 carry ltac:(lia) ltac:(nia)).
  all: lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_7 : equation_exact_entail_wit_5_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia; apply Z.div_pos; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_8 : equation_exact_entail_wit_5_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (scaled_carry__decimal_multiplication_carry carry alen i ltac:(lia) PreH15 PreH20). lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5_split_goal_9 : equation_exact_entail_wit_5_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (scaled_carry__decimal_multiplication_carry carry alen i ltac:(lia) PreH15 PreH20). lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_5 : equation_exact_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_5.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_6.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_7.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_8.
  - Goal_apply proof_of_equation_exact_entail_wit_5_split_goal_9.
Qed.

Lemma proof_of_equation_exact_entail_wit_6 : equation_exact_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hcarry : carry = 0) by lia.
  assert (Hacc := PreH22 Hcarry).
  assert (Hbound : Z.abs (Znth degree cs 0) <= 10^10000).
  { destruct PreH6 as [_ [_ [Hcs [Hb _]]]].
    apply (proj1 (Forall_Znth (fun z => Z.abs z <= 10^10000) 0 cs) Hb).
    lia. }
  sep_apply_l_atomic (coefficient_objects_extract__coefficient_objects ps cs 0 degree (n+1) ltac:(lia)).
  unfold EquationObject.
  Intros bsign blen bds.
  rename H into Hrep.
  pose proof (object_coefficient_length__coefficient_objects bds blen bsign (Znth degree cs 0) Hrep Hbound) as Hlen.
  pose proof Hrep as [[Hpos Hcap] _].
  Exists a alen asign bds blen bsign.
  LLM_pre_process ltac:(lia || assumption).
Qed.

Lemma proof_of_equation_exact_entail_wit_7_split_goal_1 : equation_exact_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_7_split_goal_2 : equation_exact_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct PreH17 as [_ [_ [Hv _]]].
  unfold EquationObjectValue in Hv.
  rewrite PreH3 in Hv.
  nia.
Qed.

Lemma proof_of_equation_exact_entail_wit_7_split_goal_3 : equation_exact_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (object_sign_bound__positive_add_entry bds blen bsign (Znth degree cs 0) PreH16).
  lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_7_split_goal_4 : equation_exact_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (object_sign_bound__positive_add_entry bds blen bsign (Znth degree cs 0) PreH16).
  lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_7 : equation_exact_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_equation_exact_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_equation_exact_entail_wit_7_split_goal_4.
Qed.

Lemma proof_of_equation_exact_entail_wit_8 : equation_exact_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits"))
    10610 (replace_Znth i (Znth i bds 0) a)).
  Intros_p Hlen. rewrite Zlength_replace_Znth in Hlen.
  Exists (replace_Znth i (Znth i bds 0) a) alen asign bds degree coefficient blen bsign (i + 1) carry.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros j Hj. destruct (Z.eq_dec j i) as [Heq|Hneq].
    + subst j. rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH23; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_9_1 : equation_exact_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_sign_bound__positive_add_entry _ _ _ _ PreH18) as Hsign.
  prop_apply (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros.
  subst bsign.
  assert (Hmax : Z.max alen blen = blen) by (apply Z.max_r; lia).
  Exists a a alen asign bds degree (Znth degree ps 0) blen blen 0 0.
  split_pure_spatial.
  - apply entry_frame__positive_add_entry.
  - split_pures; dump_pre_spatial;
      first [assumption | lia | (intros; reflexivity) | (intros; lia) |
        (rewrite (Z.min_l 0 alen) by lia;
         rewrite (Z.min_l 0 blen) by lia;
         rewrite !Zsublist_nil by lia; reflexivity)].
Qed.

Lemma proof_of_equation_exact_entail_wit_9_2 : equation_exact_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (object_sign_bound__positive_add_entry _ _ _ _ PreH18) as Hsign.
  prop_apply (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros.
  subst bsign.
  assert (Hmax : Z.max alen blen = alen) by (apply Z.max_l; lia).
  Exists a a alen asign bds degree (Znth degree ps 0) blen alen 0 0.
  split_pure_spatial.
  - apply entry_frame__positive_add_entry.
  - split_pures; dump_pre_spatial;
      first [assumption | lia | (intros; reflexivity) | (intros; lia) |
        (rewrite (Z.min_l 0 alen) by lia;
         rewrite (Z.min_l 0 blen) by lia;
         rewrite !Zsublist_nil by lia; reflexivity)].
Qed.

Lemma proof_of_equation_exact_entail_wit_10_1 : equation_exact_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610
    (replace_Znth i (Z.rem (Znth i a 0 + Znth i bds 0 + carry) 10) a)).
  Intros_p HA. rewrite Zlength_replace_Znth in HA.
  pose proof (object_length__positive_add_step bds blen asign
    (Znth degree cs 0) PreH17) as HB.
  assert (Hda : 0 <= Znth i a 0 <= 9).
  { rewrite PreH30 by lia. eapply object_digit__positive_add_step; [exact PreH28|lia]. }
  assert (Hdb : 0 <= Znth i bds 0 <= 9).
  { eapply object_digit__positive_add_step; [exact PreH17|lia]. }
  pose proof (addition_step__positive_add_step a old bds alen blen i carry
    (Znth i a 0) (Znth i bds 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hda Hdb
    ltac:(auto) ltac:(intros; lia) ltac:(auto) ltac:(intros; lia)
    PreH29 PreH30 PreH31) as [HC [HE [HS HD]]].
  Exists (replace_Znth i (Z.rem (Znth i a 0 + Znth i bds 0 + carry) 10) a) old alen asign bds degree coefficient blen limit (i+1) (Z.quot (Znth i a 0 + Znth i bds 0 + carry) 10).
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_10_2 : equation_exact_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610
    (replace_Znth i (Z.rem (0 + Znth i bds 0 + carry) 10) a)).
  Intros_p HA. rewrite Zlength_replace_Znth in HA.
  pose proof (object_length__positive_add_step bds blen asign
    (Znth degree cs 0) PreH17) as HB.
  assert (Hdb : 0 <= Znth i bds 0 <= 9).
  { eapply object_digit__positive_add_step; [exact PreH17|lia]. }
  pose proof (addition_step__positive_add_step a old bds alen blen i carry
    0 (Znth i bds 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hdb
    ltac:(intros; lia) ltac:(auto) ltac:(auto) ltac:(intros; lia)
    PreH29 PreH30 PreH31) as [HC [HE [HS HD]]].
  Exists (replace_Znth i (Z.rem (0 + Znth i bds 0 + carry) 10) a) old alen asign bds degree coefficient blen limit (i+1) (Z.quot (0 + Znth i bds 0 + carry) 10).
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_10_3 : equation_exact_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610
    (replace_Znth i (Z.rem (Znth i a 0 + 0 + carry) 10) a)).
  Intros_p HA. rewrite Zlength_replace_Znth in HA.
  pose proof (object_length__positive_add_step bds blen asign
    (Znth degree cs 0) PreH17) as HB.
  assert (Hda : 0 <= Znth i a 0 <= 9).
  { rewrite PreH30 by lia. eapply object_digit__positive_add_step; [exact PreH28|lia]. }
  pose proof (addition_step__positive_add_step a old bds alen blen i carry
    (Znth i a 0) 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hda ltac:(lia)
    ltac:(auto) ltac:(intros; lia) ltac:(intros; lia) ltac:(auto)
    PreH29 PreH30 PreH31) as [HC [HE [HS HD]]].
  Exists (replace_Znth i (Z.rem (Znth i a 0 + 0 + carry) 10) a) old alen asign bds degree coefficient blen limit (i+1) (Z.quot (Znth i a 0 + 0 + carry) 10).
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_10_4 : equation_exact_entail_wit_10_4.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_11 : equation_exact_entail_wit_11.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (opposite_object_values__subtraction_entry
    a alen asign (EquationSuffix cs degree n x * x)
    bds blen bsign (Znth degree cs 0)
    PreH23 PreH22 PreH9 PreH8 PreH7) as [Hopp [[Hblo Hbhi] [Hadec Hbdec]]].
  assert (Horder : decimal_value (sublist 0 alen a) >=
                   decimal_value (sublist 0 blen bds)).
  { rewrite Hadec, Hbdec.
    assert (Hret : retval = 0 \/ retval = 1) by lia.
    destruct Hret as [Hret | Hret].
    - pose proof (proj1 PreH4 Hret). lia.
    - pose proof (proj1 PreH5 Hret). lia. }
  prop_apply_p (IntArray.full_Zlength
    (&((acc) # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros_p Hlen.
  Exists a a alen asign bds degree (Znth degree ps 0) blen bsign retval 0 0 carry.
  split_pure_spatial.
  - cancel ((&( "coefficients" )) # Ptr |-> coefficients).
    cancel ((&( "acc" )) # Ptr |-> acc).
    cancel ((&( "n" )) # Int |-> n).
    cancel ((&( "x" )) # Int |-> x).
    cancel ((&( "degree" )) # Int |-> degree).
    cancel ((&( "coefficient" )) # Ptr |-> Znth degree ps 0).
    cancel ((&( "blen" )) # Int |-> blen).
    cancel ((&( "bsign" )) # Int |-> bsign).
    cancel ((&( "comparison" )) # Int |-> retval).
    cancel ((&( "i" )) # Int |-> 0).
    cancel ((&( "borrow" )) # Int |-> 0).
    cancel ((&( "carry" )) # Int |-> carry).
    cancel (PtrArray.full coefficients (n+1) ps).
    cancel (EquationCoefficientObjects ps cs 0 degree).
    cancel (EquationCoefficientObjects ps cs (degree+1) (n+1)).
    cancel ((&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "sign")) # Int |-> bsign).
    cancel ((&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "length")) # Int |-> blen).
    cancel (IntArray.full (&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
    cancel ((&((acc) # struct "EquationBigInt" ->ₛ "sign")) # Int |-> asign).
    cancel ((&((acc) # struct "EquationBigInt" ->ₛ "length")) # Int |-> alen).
    cancel (IntArray.full (&((acc) # struct "EquationBigInt" ->ₛ "digits")) 10610 a);
      LLM_pre_process ltac:(assumption).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    all: try solve [intros; reflexivity].
    all: try solve [intros; lia].
    all: try rewrite Z.min_l by lia.
    all: rewrite !decimal_empty__subtraction_entry; cbn; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_12_1 : equation_exact_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits"))
    10610 (replace_Znth i (Znth i a 0 - (Znth i bds 0) - borrow + 10) a)).
  Intros_p HalenArray. rewrite Zlength_replace_Znth in HalenArray.
  pose proof (object_length__subtraction_accumulator bds blen bsign
    (Znth degree cs 0) PreH17) as HblLength.
  destruct (object_facts__subtraction_accumulator old alen asign
    (EquationSuffix cs degree n x * x) PreH31)
    as [[_ [Hdo _]] _].
  pose proof (Hdo i ltac:(lia)) as Hda.
  rewrite Z.add_0_l in Hda.
  rewrite <- (PreH34 i ltac:(lia)) in Hda.
  destruct (object_facts__subtraction_accumulator bds blen bsign
    (Znth degree cs 0) PreH17) as [[_ [Hdb _]] _].
  pose proof (Hdb i ltac:(lia)) as Hdbi.
  rewrite Z.add_0_l in Hdbi.
  pose proof (decoded_sub_step__subtraction_accumulator
    a old bds alen blen i borrow (Znth i bds 0)
    (Znth i a 0 - (Znth i bds 0) - borrow + 10) 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH33 PreH34 PreH35
    ltac:(left; split; [lia|reflexivity])
    ltac:(lia) ltac:(lia)) as [Hstep [Htail Hdigits]].
  Exists (replace_Znth i (Znth i a 0 - (Znth i bds 0) - borrow + 10) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 1 carry.
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_12_2 : equation_exact_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits"))
    10610 (replace_Znth i (Znth i a 0 - (0) - borrow + 10) a)).
  Intros_p HalenArray. rewrite Zlength_replace_Znth in HalenArray.
  pose proof (object_length__subtraction_accumulator bds blen bsign
    (Znth degree cs 0) PreH17) as HblLength.
  destruct (object_facts__subtraction_accumulator old alen asign
    (EquationSuffix cs degree n x * x) PreH31)
    as [[_ [Hdo _]] _].
  pose proof (Hdo i ltac:(lia)) as Hda.
  rewrite Z.add_0_l in Hda.
  rewrite <- (PreH34 i ltac:(lia)) in Hda.
  pose proof (decoded_sub_step__subtraction_accumulator
    a old bds alen blen i borrow (0)
    (Znth i a 0 - (0) - borrow + 10) 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH33 PreH34 PreH35
    ltac:(right; split; [lia|reflexivity])
    ltac:(lia) ltac:(lia)) as [Hstep [Htail Hdigits]].
  Exists (replace_Znth i (Znth i a 0 - (0) - borrow + 10) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 1 carry.
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_12_3 : equation_exact_entail_wit_12_3.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits"))
    10610 (replace_Znth i (Znth i a 0 - (Znth i bds 0) - borrow) a)).
  Intros_p HalenArray. rewrite Zlength_replace_Znth in HalenArray.
  pose proof (object_length__subtraction_accumulator bds blen bsign
    (Znth degree cs 0) PreH17) as HblLength.
  destruct (object_facts__subtraction_accumulator old alen asign
    (EquationSuffix cs degree n x * x) PreH31)
    as [[_ [Hdo _]] _].
  pose proof (Hdo i ltac:(lia)) as Hda.
  rewrite Z.add_0_l in Hda.
  rewrite <- (PreH34 i ltac:(lia)) in Hda.
  destruct (object_facts__subtraction_accumulator bds blen bsign
    (Znth degree cs 0) PreH17) as [[_ [Hdb _]] _].
  pose proof (Hdb i ltac:(lia)) as Hdbi.
  rewrite Z.add_0_l in Hdbi.
  pose proof (decoded_sub_step__subtraction_accumulator
    a old bds alen blen i borrow (Znth i bds 0)
    (Znth i a 0 - (Znth i bds 0) - borrow) 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH33 PreH34 PreH35
    ltac:(left; split; [lia|reflexivity])
    ltac:(lia) ltac:(lia)) as [Hstep [Htail Hdigits]].
  Exists (replace_Znth i (Znth i a 0 - (Znth i bds 0) - borrow) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 0 carry.
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_12_4 : equation_exact_entail_wit_12_4.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits"))
    10610 (replace_Znth i (Znth i a 0 - (0) - borrow) a)).
  Intros_p HalenArray. rewrite Zlength_replace_Znth in HalenArray.
  pose proof (object_length__subtraction_accumulator bds blen bsign
    (Znth degree cs 0) PreH17) as HblLength.
  destruct (object_facts__subtraction_accumulator old alen asign
    (EquationSuffix cs degree n x * x) PreH31)
    as [[_ [Hdo _]] _].
  pose proof (Hdo i ltac:(lia)) as Hda.
  rewrite Z.add_0_l in Hda.
  rewrite <- (PreH34 i ltac:(lia)) in Hda.
  pose proof (decoded_sub_step__subtraction_accumulator
    a old bds alen blen i borrow (0)
    (Znth i a 0 - (0) - borrow) 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH33 PreH34 PreH35
    ltac:(right; split; [lia|reflexivity])
    ltac:(lia) ltac:(lia)) as [Hstep [Htail Hdigits]].
  Exists (replace_Znth i (Znth i a 0 - (0) - borrow) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 0 carry.
  LLM_pre_process ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_13 : equation_exact_entail_wit_13.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (opposite_object_values__subtraction_entry
    a alen asign (EquationSuffix cs degree n x * x)
    bds blen bsign (Znth degree cs 0)
    PreH23 PreH22 PreH9 PreH8 PreH7) as [Hopp [[Hblo Hbhi] [Hadec Hbdec]]].
  assert (Horder : decimal_value (sublist 0 alen a) <
                   decimal_value (sublist 0 blen bds)).
  { rewrite Hadec, Hbdec. apply (proj1 PreH6). lia. }
  prop_apply_p (IntArray.full_Zlength
    (&((acc) # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros_p Hlen.
  Exists a a alen asign bds degree (Znth degree ps 0) blen bsign retval 0 0 carry.
  split_pure_spatial.
  - cancel ((&( "coefficients" )) # Ptr |-> coefficients).
    cancel ((&( "acc" )) # Ptr |-> acc).
    cancel ((&( "n" )) # Int |-> n).
    cancel ((&( "x" )) # Int |-> x).
    cancel ((&( "degree" )) # Int |-> degree).
    cancel ((&( "coefficient" )) # Ptr |-> Znth degree ps 0).
    cancel ((&( "blen" )) # Int |-> blen).
    cancel ((&( "bsign" )) # Int |-> bsign).
    cancel ((&( "comparison" )) # Int |-> retval).
    cancel ((&( "i" )) # Int |-> 0).
    cancel ((&( "borrow" )) # Int |-> 0).
    cancel ((&( "carry" )) # Int |-> carry).
    cancel (PtrArray.full coefficients (n+1) ps).
    cancel (EquationCoefficientObjects ps cs 0 degree).
    cancel (EquationCoefficientObjects ps cs (degree+1) (n+1)).
    cancel ((&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "sign")) # Int |-> bsign).
    cancel ((&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "length")) # Int |-> blen).
    cancel (IntArray.full (&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
    cancel ((&((acc) # struct "EquationBigInt" ->ₛ "sign")) # Int |-> asign).
    cancel ((&((acc) # struct "EquationBigInt" ->ₛ "length")) # Int |-> alen).
    cancel (IntArray.full (&((acc) # struct "EquationBigInt" ->ₛ "digits")) 10610 a);
      LLM_pre_process ltac:(assumption).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    all: try solve [intros; reflexivity].
    all: try solve [intros; lia].
    all: try rewrite Z.min_l by lia.
    all: rewrite !decimal_empty__subtraction_entry; cbn; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_14_1 : equation_exact_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 (replace_Znth i (Znth i bds 0 - Znth i a 0 - borrow + 10) a)).
  Intros_p HarrayA.
  prop_apply_p (IntArray.full_Zlength
    (&(coefficient # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
  Intros_p HarrayB.
  rewrite Zlength_replace_Znth in HarrayA.
  pose proof (object_facts__subtraction_coefficient bds blen bsign
    (Znth degree cs 0) PreH17) as [HmagB _].
  pose proof (object_facts__subtraction_coefficient old alen asign
    (EquationSuffix cs degree n x * x) PreH31) as [HmagA _].
  destruct HmagB as [Hb [HdigitsB HtopB]].
  destruct HmagA as [Ha [HdigitsA HtopA]].
  pose proof (HdigitsB i ltac:(lia)) as Hdb.
  replace (0+i) with i in Hdb by lia.
  assert (Hda : 0 <= Znth i a 0 <= 9).
  { rewrite (PreH34 i ltac:(lia)).
    pose proof (HdigitsA i ltac:(lia)) as H.
    replace (0+i) with i in H by lia. exact H. }
  pose proof (reverse_sub_step__subtraction_coefficient
    bds a old alen i borrow (Znth i a 0) (Znth i bds 0 - Znth i a 0 - borrow + 10) 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros; reflexivity)
    ltac:(intros; lia)
    PreH34 PreH35 PreH33 ltac:(ring))
    as [Hnum [Hsuffix Hprocessed]].
  Exists (replace_Znth i (Znth i bds 0 - Znth i a 0 - borrow + 10) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 1 carry.
  split_pure_spatial.
  - repeat progress cancel; LLM_pre_process ltac:(assumption).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_equation_exact_entail_wit_14_2 : equation_exact_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 (replace_Znth i (Znth i bds 0 - 0 - borrow + 10) a)).
  Intros_p HarrayA.
  prop_apply_p (IntArray.full_Zlength
    (&(coefficient # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
  Intros_p HarrayB.
  rewrite Zlength_replace_Znth in HarrayA.
  pose proof (object_facts__subtraction_coefficient bds blen bsign
    (Znth degree cs 0) PreH17) as [HmagB _].
  pose proof (object_facts__subtraction_coefficient old alen asign
    (EquationSuffix cs degree n x * x) PreH31) as [HmagA _].
  destruct HmagB as [Hb [HdigitsB HtopB]].
  destruct HmagA as [Ha [HdigitsA HtopA]].
  pose proof (HdigitsB i ltac:(lia)) as Hdb.
  replace (0+i) with i in Hdb by lia.
  pose proof (reverse_sub_step__subtraction_coefficient
    bds a old alen i borrow (0) (Znth i bds 0 - 0 - borrow + 10) 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros; lia)
    ltac:(intros; reflexivity)
    PreH34 PreH35 PreH33 ltac:(ring))
    as [Hnum [Hsuffix Hprocessed]].
  Exists (replace_Znth i (Znth i bds 0 - 0 - borrow + 10) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 1 carry.
  split_pure_spatial.
  - repeat progress cancel; LLM_pre_process ltac:(assumption).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_equation_exact_entail_wit_14_3 : equation_exact_entail_wit_14_3.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 (replace_Znth i (Znth i bds 0 - Znth i a 0 - borrow) a)).
  Intros_p HarrayA.
  prop_apply_p (IntArray.full_Zlength
    (&(coefficient # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
  Intros_p HarrayB.
  rewrite Zlength_replace_Znth in HarrayA.
  pose proof (object_facts__subtraction_coefficient bds blen bsign
    (Znth degree cs 0) PreH17) as [HmagB _].
  pose proof (object_facts__subtraction_coefficient old alen asign
    (EquationSuffix cs degree n x * x) PreH31) as [HmagA _].
  destruct HmagB as [Hb [HdigitsB HtopB]].
  destruct HmagA as [Ha [HdigitsA HtopA]].
  pose proof (HdigitsB i ltac:(lia)) as Hdb.
  replace (0+i) with i in Hdb by lia.
  assert (Hda : 0 <= Znth i a 0 <= 9).
  { rewrite (PreH34 i ltac:(lia)).
    pose proof (HdigitsA i ltac:(lia)) as H.
    replace (0+i) with i in H by lia. exact H. }
  pose proof (reverse_sub_step__subtraction_coefficient
    bds a old alen i borrow (Znth i a 0) (Znth i bds 0 - Znth i a 0 - borrow) 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros; reflexivity)
    ltac:(intros; lia)
    PreH34 PreH35 PreH33 ltac:(ring))
    as [Hnum [Hsuffix Hprocessed]].
  Exists (replace_Znth i (Znth i bds 0 - Znth i a 0 - borrow) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 0 carry.
  split_pure_spatial.
  - repeat progress cancel; LLM_pre_process ltac:(assumption).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_equation_exact_entail_wit_14_4 : equation_exact_entail_wit_14_4.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 (replace_Znth i (Znth i bds 0 - 0 - borrow) a)).
  Intros_p HarrayA.
  prop_apply_p (IntArray.full_Zlength
    (&(coefficient # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
  Intros_p HarrayB.
  rewrite Zlength_replace_Znth in HarrayA.
  pose proof (object_facts__subtraction_coefficient bds blen bsign
    (Znth degree cs 0) PreH17) as [HmagB _].
  pose proof (object_facts__subtraction_coefficient old alen asign
    (EquationSuffix cs degree n x * x) PreH31) as [HmagA _].
  destruct HmagB as [Hb [HdigitsB HtopB]].
  destruct HmagA as [Ha [HdigitsA HtopA]].
  pose proof (HdigitsB i ltac:(lia)) as Hdb.
  replace (0+i) with i in Hdb by lia.
  pose proof (reverse_sub_step__subtraction_coefficient
    bds a old alen i borrow (0) (Znth i bds 0 - 0 - borrow) 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(intros; lia)
    ltac:(intros; reflexivity)
    PreH34 PreH35 PreH33 ltac:(ring))
    as [Hnum [Hsuffix Hprocessed]].
  Exists (replace_Znth i (Znth i bds 0 - 0 - borrow) a) old alen asign bds degree coefficient blen bsign comparison (i+1) 0 carry.
  split_pure_spatial.
  - repeat progress cancel; LLM_pre_process ltac:(assumption).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_equation_exact_entail_wit_15_1 : equation_exact_entail_wit_15_1.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros_p Ha.
  assert (Hi : i = alen) by lia. subst i.
  pose proof (finish_difference__subtraction_result a old bds
    alen blen asign bsign
    (EquationSuffix cs degree n x * x)
    (Znth degree cs 0) borrow
    ltac:(lia) PreH29 PreH15 PreH18 PreH19
    ltac:(lia) PreH33 ltac:(lia) PreH31)
    as [Hborrow [Hsign [Hbsign Hsum]]].
  pose proof (suffix_step__decimal_subtraction_exits cs degree n x
    ltac:(lia)) as Hstep.
  assert (Hresult : asign * decimal_value (sublist 0 alen a) =
    EquationSuffix cs (degree-1) n x).
  { rewrite Hsum, Hstep. ring. }
  Exists a alen asign bds degree coefficient blen bsign comparison alen carry borrow.
  entailer_with ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_15_2 : equation_exact_entail_wit_15_2.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength
    (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros_p Ha.
  assert (Hi : i = blen) by lia. subst i.
  pose proof (finish_difference__subtraction_result a bds old
    blen alen bsign asign (Znth degree cs 0)
    (EquationSuffix cs degree n x * x) borrow
    ltac:(lia) PreH15 PreH29 ltac:(lia) ltac:(lia)
    ltac:(lia) PreH33 ltac:(lia) PreH31)
    as [Hborrow [Hsign [Hasign Hsum]]].
  pose proof (suffix_step__decimal_subtraction_exits cs degree n x
    ltac:(lia)) as Hstep.
  assert (Hresult : bsign * decimal_value (sublist 0 blen a) =
    EquationSuffix cs (degree-1) n x).
  { rewrite Hsum, Hstep. reflexivity. }
  Exists a blen bsign bds degree coefficient blen bsign comparison blen carry borrow.
  entailer_with ltac:(assumption || lia).
Qed.

Lemma proof_of_equation_exact_entail_wit_16 : equation_exact_entail_wit_16.
Proof.
  LLM_pre_process ltac:(assumption).
  prop_apply_p (IntArray.full_Zlength (&(acc # struct "EquationBigInt" ->ₛ "digits")) 10610 a).
  Intros_p Ha.
  assert (Hv : asign * decimal_value (sublist 0 (alen-1) a) = EquationSuffix cs (degree-1) n x).
  { rewrite trim_value__trimming_and_zero by lia. exact PreH30. }
  Exists a (alen-1) asign bds degree coefficient blen bsign comparison i carry borrow.
  LLM_pre_process ltac:(lia || (intros j Hj; apply PreH29; lia) || assumption).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_1_split_goal_1 : equation_exact_entail_wit_17_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite suffix_step__coefficient_copy_and_zero by lia.
  rewrite PreH28. simpl.
  replace (Znth degree cs 0 + 0) with (Znth degree cs 0) by lia.
  eapply object_active_ext__coefficient_copy; [exact PreH5 | exact PreH21 |].
  intros j Hj. apply PreH29. lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_1_split_goal_spatial : equation_exact_entail_wit_17_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__trimming_and_zero ps cs 0 degree (n+1) coefficient bds blen bsign ltac:(lia) PreH16 PreH21).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_1 : equation_exact_entail_wit_17_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_1_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_1_split_goal_1.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_2_split_goal_1 : equation_exact_entail_wit_17_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : i=limit) by lia. subst i.
  assert (Hc : carry=1) by lia. subst carry.
  rewrite Zlength_replace_Znth in PreH6.
  assert (Hla : alen<=limit) by (rewrite PreH26; apply Z.le_max_l).
  assert (Hlb : blen<=limit) by (rewrite PreH26; apply Z.le_max_r).
  rewrite !Z.min_r in PreH34 by lia.
  assert (Hr : EquationObjectRep (replace_Znth limit 1 a) (limit+1) asign
    (EquationSuffix cs (degree-1) n x) /\ limit+1<=10001+6*(n-(degree-1))).
  { eapply horner_add_with_carry_inclusive__positive_add_result with (old:=old) (b:=bds) (la:=alen) (lb:=blen); eauto; try lia.
    all: nia. }
  exact (proj1 Hr).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_2_split_goal_2 : equation_exact_entail_wit_17_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : i=limit) by lia. subst i.
  assert (Hc : carry=1) by lia. subst carry.
  rewrite Zlength_replace_Znth in PreH6.
  assert (Hla : alen<=limit) by (rewrite PreH26; apply Z.le_max_l).
  assert (Hlb : blen<=limit) by (rewrite PreH26; apply Z.le_max_r).
  rewrite !Z.min_r in PreH34 by lia.
  assert (Hr : EquationObjectRep (replace_Znth limit 1 a) (limit+1) asign
    (EquationSuffix cs (degree-1) n x) /\ limit+1<=10001+6*(n-(degree-1))).
  { eapply horner_add_with_carry_inclusive__positive_add_result with (old:=old) (b:=bds) (la:=alen) (lb:=blen); eauto; try lia.
    all: nia. }
  exact (proj2 Hr).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_2_split_goal_spatial : equation_exact_entail_wit_17_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst coefficient.
  sep_apply_r_atomic (coefficient_objects_join__positive_add_result ps cs 0 degree (n+1) ltac:(lia)).
  cancel (EquationCoefficientObjects ps cs 0 degree).
  cancel (EquationCoefficientObjects ps cs (degree+1) (n+1)).
  set (p := Znth degree ps 0) in *.
  unfold EquationObject. Exists asign blen bds.
  split_pure_spatial.
  - cancel.
    cancel (&(p # struct "EquationBigInt" ->ₛ "sign") # Int |-> asign).
    all: cancel (&(p # struct "EquationBigInt" ->ₛ "length") # Int |-> blen).
    all: cancel.
  - split_pures. dump_pre_spatial. exact PreH22.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_2 : equation_exact_entail_wit_17_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_2_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_2_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_17_2_split_goal_2.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_3_split_goal_1 : equation_exact_entail_wit_17_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : i=limit) by lia. subst i. subst carry.
  assert (Hla : alen<=limit) by (rewrite PreH26; apply Z.le_max_l).
  assert (Hlb : blen<=limit) by (rewrite PreH26; apply Z.le_max_r).
  rewrite !Z.min_r in PreH34 by lia.
  assert (Hr : EquationObjectRep a limit asign
    (EquationSuffix cs (degree-1) n x) /\ limit<=10001+6*(n-(degree-1))).
  { eapply horner_add_no_carry_inclusive__positive_add_result with (old:=old) (b:=bds) (la:=alen) (lb:=blen); eauto; try lia.
    all: nia. }
  exact (proj1 Hr).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_3_split_goal_2 : equation_exact_entail_wit_17_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : i=limit) by lia. subst i. subst carry.
  assert (Hla : alen<=limit) by (rewrite PreH26; apply Z.le_max_l).
  assert (Hlb : blen<=limit) by (rewrite PreH26; apply Z.le_max_r).
  rewrite !Z.min_r in PreH34 by lia.
  assert (Hr : EquationObjectRep a limit asign
    (EquationSuffix cs (degree-1) n x) /\ limit<=10001+6*(n-(degree-1))).
  { eapply horner_add_no_carry_inclusive__positive_add_result with (old:=old) (b:=bds) (la:=alen) (lb:=blen); eauto; try lia.
    all: nia. }
  exact (proj2 Hr).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_3_split_goal_3 : equation_exact_entail_wit_17_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_3_split_goal_spatial : equation_exact_entail_wit_17_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst coefficient.
  sep_apply_r_atomic (coefficient_objects_join__positive_add_result ps cs 0 degree (n+1) ltac:(lia)).
  cancel (EquationCoefficientObjects ps cs 0 degree).
  cancel (EquationCoefficientObjects ps cs (degree+1) (n+1)).
  set (p := Znth degree ps 0) in *.
  unfold EquationObject. Exists asign blen bds.
  split_pure_spatial.
  - cancel.
    cancel (&(p # struct "EquationBigInt" ->ₛ "sign") # Int |-> asign).
    all: cancel (&(p # struct "EquationBigInt" ->ₛ "length") # Int |-> blen).
    all: cancel.
  - split_pures. dump_pre_spatial. exact PreH22.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_3 : equation_exact_entail_wit_17_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_3_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_3_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_17_3_split_goal_2.
  - Goal_apply proof_of_equation_exact_entail_wit_17_3_split_goal_3.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_4_split_goal_1 : equation_exact_entail_wit_17_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply zero_result__trimming_and_zero; eauto.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_4_split_goal_spatial : equation_exact_entail_wit_17_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__trimming_and_zero ps cs 0 degree (n+1) coefficient bds blen bsign ltac:(lia) PreH18 PreH23).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_4 : equation_exact_entail_wit_17_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_4_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_4_split_goal_1.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_5_split_goal_1 : equation_exact_entail_wit_17_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  eapply nonzero_result__trimming_and_zero; eauto; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_5_split_goal_2 : equation_exact_entail_wit_17_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  eapply (object_capacity_inclusive__trim_normalize cs n x (degree-1) a alen asign); eauto; try lia.
  eapply nonzero_result__trimming_and_zero; eauto; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_5_split_goal_spatial : equation_exact_entail_wit_17_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(assumption).
  sep_apply_l_atomic (coefficient_fields_join__trimming_and_zero ps cs 0 degree (n+1) coefficient bds blen bsign ltac:(lia) PreH18 PreH23);
    LLM_pre_process ltac:(assumption).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_5 : equation_exact_entail_wit_17_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_5_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_5_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_17_5_split_goal_2.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_6_split_goal_1 : equation_exact_entail_wit_17_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst alen.
  eapply nonzero_result__trimming_and_zero; eauto; lia.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_6_split_goal_spatial : equation_exact_entail_wit_17_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__trimming_and_zero ps cs 0 degree (n+1) coefficient bds blen bsign ltac:(lia) PreH18 PreH23).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_exact_entail_wit_17_6 : equation_exact_entail_wit_17_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_6_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_6_split_goal_1.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_7_split_goal_1 : equation_exact_entail_wit_17_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hz : Znth degree cs 0 = 0).
  { destruct PreH21 as [_ [_ [Hv _]]].
    unfold EquationObjectValue in Hv. rewrite PreH7 in Hv. simpl in Hv. exact Hv. }
  rewrite suffix_step__capacity_and_positive_addition by lia.
  rewrite Hz. simpl. exact PreH22.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_7_split_goal_2 : equation_exact_entail_wit_17_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hz : Znth degree cs 0 = 0).
  { destruct PreH21 as [_ [_ [Hv _]]].
    unfold EquationObjectValue in Hv. rewrite PreH7 in Hv. simpl in Hv. exact Hv. }
  eapply (object_capacity_inclusive__trim_normalize cs n x (degree-1) a alen asign); eauto; try lia.
  rewrite suffix_step__capacity_and_positive_addition by lia.
  rewrite Hz. simpl. exact PreH22.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_7_split_goal_spatial : equation_exact_entail_wit_17_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_r_atomic (coefficient_objects_join__exact_control ps cs 0 degree (n+1) ltac:(lia)).
  cancel (EquationCoefficientObjects ps cs 0 degree).
  cancel (EquationCoefficientObjects ps cs (degree+1) (n+1)).
  unfold EquationObject. Exists bsign blen bds.
  split_pure_spatial.
  - cancel ((&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "sign")) # Int |-> bsign).
    cancel ((&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "length")) # Int |-> blen).
    cancel (IntArray.full (&(((Znth degree ps 0)) # struct "EquationBigInt" ->ₛ "digits")) 10610 bds).
  - split_pures. dump_pre_spatial. exact PreH21.
Qed.

Lemma proof_of_equation_exact_entail_wit_17_7 : equation_exact_entail_wit_17_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_entail_wit_17_7_split_goal_spatial.
  - Goal_apply proof_of_equation_exact_entail_wit_17_7_split_goal_1.
  - Goal_apply proof_of_equation_exact_entail_wit_17_7_split_goal_2.
Qed.

Lemma proof_of_equation_exact_return_wit_1_split_goal_1 : equation_exact_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : degree = -1) by lia.
  subst degree.
  destruct PreH7 as [_ [_ [Hlen _]]].
  rewrite (suffix_polynomial__modular_horner_and_rejection cs n x Hlen) in PreH13.
  exact PreH13.
Qed.

Lemma proof_of_equation_exact_return_wit_1_split_goal_2 : equation_exact_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : degree = -1) by lia.
  subst degree.
  destruct PreH7 as [_ [_ [Hlen _]]].
  rewrite (suffix_polynomial__modular_horner_and_rejection cs n x Hlen) in PreH13.
  pose proof (object_facts__trimming_and_zero a alen asign (EquationPolynomial cs x) PreH13) as [_ [_ [_ Hz]]].
  split; intro H; [lia|apply Hz in H; contradiction].
Qed.

Lemma proof_of_equation_exact_return_wit_1 : equation_exact_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_return_wit_1_split_goal_1.
  - Goal_apply proof_of_equation_exact_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_equation_exact_return_wit_2_split_goal_1 : equation_exact_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : degree = -1) by lia.
  subst degree.
  destruct PreH7 as [_ [_ [Hlen _]]].
  rewrite (suffix_polynomial__modular_horner_and_rejection cs n x Hlen) in PreH13.
  rewrite <- PreH1.
  exact PreH13.
Qed.

Lemma proof_of_equation_exact_return_wit_2_split_goal_2 : equation_exact_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : degree = -1) by lia.
  subst degree.
  destruct PreH7 as [_ [_ [Hlen _]]].
  rewrite (suffix_polynomial__modular_horner_and_rejection cs n x Hlen) in PreH13.
  pose proof (object_facts__trimming_and_zero a alen asign (EquationPolynomial cs x) PreH13) as [_ [_ [_ Hz]]].
  split; intro H; [apply Hz; exact PreH1|reflexivity].
Qed.

Lemma proof_of_equation_exact_return_wit_2 : equation_exact_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_exact_return_wit_2_split_goal_1.
  - Goal_apply proof_of_equation_exact_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_equation_safety_wit_36_split_goal_1 : equation_safety_wit_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH16 degree ltac:(lia)) as Hres.
  destruct Hres as [[Hlo Hhi] Heq].
  pose proof (Z.le_min_l m (small-1)).
  subst limit.
  change (((value*r) + Znth degree ss 0) <= 9223372036854775807).
  nia.
Qed.

Lemma proof_of_equation_safety_wit_36_split_goal_2 : equation_safety_wit_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH16 degree ltac:(lia)) as Hres.
  destruct Hres as [[Hlo Hhi] Heq].
  pose proof (Z.le_min_l m (small-1)).
  subst limit.
  change ((-9223372036854775808) <= ((value*r) + Znth degree ss 0)).
  nia.
Qed.

Lemma proof_of_equation_safety_wit_36 : equation_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_equation_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_equation_safety_wit_43_split_goal_1 : equation_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_safety_wit_43_split_goal_2 : equation_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_safety_wit_43 : equation_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_equation_safety_wit_43_split_goal_2.
Qed.

Lemma proof_of_equation_safety_wit_45_split_goal_1 : equation_safety_wit_45_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_safety_wit_45_split_goal_2 : equation_safety_wit_45_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_safety_wit_45 : equation_safety_wit_45.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_safety_wit_45_split_goal_1.
  - Goal_apply proof_of_equation_safety_wit_45_split_goal_2.
Qed.

Lemma proof_of_equation_safety_wit_51_split_goal_1 : equation_safety_wit_51_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength classes 101 cl).
  Intros_p Hcl.
  dump_pre_spatial.
  pose proof (class_nth_bounds__enumeration_safety cs small limit cl class_count j ltac:(lia) ltac:(lia) PreH21) as Hb.
  pose proof (Z.le_min_l m (small-1)). lia.
Qed.

Lemma proof_of_equation_safety_wit_51_split_goal_2 : equation_safety_wit_51_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength classes 101 cl).
  Intros_p Hcl.
  dump_pre_spatial.
  pose proof (class_nth_bounds__enumeration_safety cs small limit cl class_count j ltac:(lia) ltac:(lia) PreH21) as Hb.
  pose proof (Z.le_min_l m (small-1)). lia.
Qed.

Lemma proof_of_equation_safety_wit_51 : equation_safety_wit_51.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_safety_wit_51_split_goal_1.
  - Goal_apply proof_of_equation_safety_wit_51_split_goal_2.
Qed.

Lemma proof_of_equation_safety_wit_57_split_goal_1 : equation_safety_wit_57_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH17 degree ltac:(lia)) as [[Hr0 Hrp] Hreq].
  dump_pre_spatial. change ((value*x+Znth degree rs 0)<=9223372036854775807). nia.
Qed.

Lemma proof_of_equation_safety_wit_57_split_goal_2 : equation_safety_wit_57_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH17 degree ltac:(lia)) as [[Hr0 Hrp] Hreq].
  dump_pre_spatial. change (-9223372036854775808 <= (value*x+Znth degree rs 0)). nia.
Qed.

Lemma proof_of_equation_safety_wit_57 : equation_safety_wit_57.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_safety_wit_57_split_goal_1.
  - Goal_apply proof_of_equation_safety_wit_57_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_1 : equation_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 sep_apply_l_atomic (coefficient_objects_extract__coefficient_objects ps cs 0 n (n+1) ltac:(lia)).
 unfold EquationObject. Intros sign len ds. rename H into Hr.
 pose proof (object_coefficient_length__coefficient_objects ds len sign (Znth n cs 0) Hr (fast_bound__coefficient_extraction cs n m n ltac:(assumption) ltac:(lia))) as Hlen.
 pose proof Hr as Hrange. destruct Hrange as [[Hlo Hhi] _].
 Exists ds len sign. LLM_pre_process ltac:(lia || assumption).
Qed.

Lemma proof_of_equation_entail_wit_2_split_goal_1 : equation_entail_wit_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial. unfold EquationResidues. intros; lia.
Qed.

Lemma proof_of_equation_entail_wit_2_split_goal_2 : equation_entail_wit_2_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial. unfold EquationResidues. intros; lia.
Qed.

Lemma proof_of_equation_entail_wit_2_split_goal_3 : equation_entail_wit_2_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite He. assumption.
Qed.

Lemma proof_of_equation_entail_wit_2_split_goal_4 : equation_entail_wit_2_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite He. assumption.
Qed.

Lemma proof_of_equation_entail_wit_2_split_goal_spatial : equation_entail_wit_2_split_goal_spatial.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 sep_apply_l_atomic (coefficient_fields_join__coefficient_residues ps cs 0 n (n+1) bds blen bsign ltac:(lia) ltac:(assumption)). cancel.
Qed.

Lemma proof_of_equation_entail_wit_2 : equation_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_equation_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_equation_entail_wit_3 : equation_entail_wit_3.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 sep_apply_l_atomic (coefficient_objects_extract__coefficient_objects ps cs 0 i (n+1) ltac:(lia)).
 unfold EquationObject. Intros sign len ds. rename H into Hr.
 pose proof (object_coefficient_length__coefficient_objects ds len sign (Znth i cs 0) Hr (fast_bound__coefficient_extraction cs n m i ltac:(assumption) ltac:(lia))) as Hlen.
 pose proof Hr as Hrange. destruct Hrange as [[Hlo Hhi] _].
 Exists rs ss ds len sign. LLM_pre_process ltac:(lia || assumption).
Qed.

Lemma proof_of_equation_entail_wit_4_1_split_goal_1 : equation_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < p) by lia.
  assert (Hrange : 0 <= retval_2 < p) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval_2 = Z.rem (decimal_value (sublist 0 blen bds)) p) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) p retval_2 Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - apply Hnegative. split; assumption.
Qed.

Lemma proof_of_equation_entail_wit_4_1_split_goal_2 : equation_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < small) by lia.
  assert (Hrange : 0 <= retval < small) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval = Z.rem (decimal_value (sublist 0 blen bds)) small) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) small retval Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - assert (Hzero : retval = 0) by assumption. specialize (Hpositive (or_intror Hzero)). rewrite Hzero in Hpositive. exact Hpositive.
Qed.

Lemma proof_of_equation_entail_wit_4_1_split_goal_spatial : equation_entail_wit_4_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__coefficient_residues ps cs 0 i (n+1) bds blen bsign ltac:(lia) ltac:(assumption)).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_entail_wit_4_1 : equation_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_4_1_split_goal_spatial.
  - Goal_apply proof_of_equation_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_4_2_split_goal_1 : equation_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < p) by lia.
  assert (Hrange : 0 <= retval_2 < p) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval_2 = Z.rem (decimal_value (sublist 0 blen bds)) p) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) p retval_2 Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - apply Hnegative. split; assumption.
Qed.

Lemma proof_of_equation_entail_wit_4_2_split_goal_2 : equation_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < small) by lia.
  assert (Hrange : 0 <= retval < small) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval = Z.rem (decimal_value (sublist 0 blen bds)) small) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) small retval Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - apply Hnegative. split; assumption.
Qed.

Lemma proof_of_equation_entail_wit_4_2_split_goal_spatial : equation_entail_wit_4_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__coefficient_residues ps cs 0 i (n+1) bds blen bsign ltac:(lia) ltac:(assumption)).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_entail_wit_4_2 : equation_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_4_2_split_goal_spatial.
  - Goal_apply proof_of_equation_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_4_3_split_goal_1 : equation_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < p) by lia.
  assert (Hrange : 0 <= retval_2 < p) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval_2 = Z.rem (decimal_value (sublist 0 blen bds)) p) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) p retval_2 Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - apply Hpositive. left. lia.
Qed.

Lemma proof_of_equation_entail_wit_4_3_split_goal_2 : equation_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < small) by lia.
  assert (Hrange : 0 <= retval < small) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval = Z.rem (decimal_value (sublist 0 blen bds)) small) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) small retval Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - apply Hpositive. left. lia.
Qed.

Lemma proof_of_equation_entail_wit_4_3_split_goal_spatial : equation_entail_wit_4_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__coefficient_residues ps cs 0 i (n+1) bds blen bsign ltac:(lia) ltac:(assumption)).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_entail_wit_4_3 : equation_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_4_3_split_goal_spatial.
  - Goal_apply proof_of_equation_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_4_3_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_4_4_split_goal_1 : equation_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < p) by lia.
  assert (Hrange : 0 <= retval_2 < p) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval_2 = Z.rem (decimal_value (sublist 0 blen bds)) p) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) p retval_2 Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - assert (Hzero : retval_2 = 0) by assumption. specialize (Hpositive (or_intror Hzero)). rewrite Hzero in Hpositive. exact Hpositive.
Qed.

Lemma proof_of_equation_entail_wit_4_4_split_goal_2 : equation_entail_wit_4_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < small) by lia.
  assert (Hrange : 0 <= retval < small) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval = Z.rem (decimal_value (sublist 0 blen bds)) small) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) small retval Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - assert (Hzero : retval = 0) by assumption. specialize (Hpositive (or_intror Hzero)). rewrite Hzero in Hpositive. exact Hpositive.
Qed.

Lemma proof_of_equation_entail_wit_4_4_split_goal_spatial : equation_entail_wit_4_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__coefficient_residues ps cs 0 i (n+1) bds blen bsign ltac:(lia) ltac:(assumption)).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_entail_wit_4_4 : equation_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_4_4_split_goal_spatial.
  - Goal_apply proof_of_equation_entail_wit_4_4_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_4_4_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_4_5_split_goal_1 : equation_entail_wit_4_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < p) by lia.
  assert (Hrange : 0 <= retval_2 < p) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval_2 = Z.rem (decimal_value (sublist 0 blen bds)) p) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) p retval_2 Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - assert (Hzero : retval_2 = 0) by assumption. specialize (Hpositive (or_intror Hzero)). rewrite Hzero in Hpositive. exact Hpositive.
Qed.

Lemma proof_of_equation_entail_wit_4_5_split_goal_2 : equation_entail_wit_4_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hmodulus : 0 < small) by lia.
  assert (Hrange : 0 <= retval < small) by lia.
  assert (Hrep : EquationObjectRep bds blen bsign (Znth i cs 0)) by assumption.
  assert (Hremainder : retval = Z.rem (decimal_value (sublist 0 blen bds)) small) by assumption.
  destruct (signed_residue__coefficient_residues bds blen bsign (Znth i cs 0) small retval Hrep Hmodulus Hrange Hremainder) as [Hnegative Hpositive].
  eapply residues_update__coefficient_residues.
  - eassumption.
  - repeat rewrite Zlength_replace_Znth in *. lia.
  - apply Hnegative. split; assumption.
Qed.

Lemma proof_of_equation_entail_wit_4_5_split_goal_spatial : equation_entail_wit_4_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (coefficient_fields_join__coefficient_residues ps cs 0 i (n+1) bds blen bsign ltac:(lia) ltac:(assumption)).
  cancel (EquationCoefficientObjects ps cs 0 (n+1)).
Qed.

Lemma proof_of_equation_entail_wit_4_5 : equation_entail_wit_4_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_4_5_split_goal_spatial.
  - Goal_apply proof_of_equation_entail_wit_4_5_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_4_5_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_1 : equation_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (EquationClasses cs small 0 nil).
  split; [apply mono_inc_nil|]. intros r. simpl. split; [tauto|lia].
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_2 : equation_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.min_glb m (small-1) 0 ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_3 : equation_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (n+1) with i by lia; exact PreH26.
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_4 : equation_entail_wit_5_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (n+1) with i by lia; exact PreH25.
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_5 : equation_entail_wit_5_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.min_l by lia; reflexivity.
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_6 : equation_entail_wit_5_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.min_l by lia; reflexivity.
Qed.

Lemma proof_of_equation_entail_wit_5_1_split_goal_7 : equation_entail_wit_5_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.min_l by lia; reflexivity.
Qed.

Lemma proof_of_equation_entail_wit_5_1 : equation_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_6.
  - Goal_apply proof_of_equation_entail_wit_5_1_split_goal_7.
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_1 : equation_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (EquationClasses cs small 0 nil).
  split; [apply mono_inc_nil|]. intros r. simpl. split; [tauto|lia].
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_2 : equation_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.min_glb m (small-1) 0 ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_3 : equation_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (n+1) with i by lia; exact PreH26.
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_4 : equation_entail_wit_5_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (n+1) with i by lia; exact PreH25.
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_5 : equation_entail_wit_5_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_6 : equation_entail_wit_5_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_equation_entail_wit_5_2_split_goal_7 : equation_entail_wit_5_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.min_r by lia; reflexivity.
Qed.

Lemma proof_of_equation_entail_wit_5_2 : equation_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_6.
  - Goal_apply proof_of_equation_entail_wit_5_2_split_goal_7.
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_1 : equation_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.mod_pos_bound (EquationSuffix cs (n-1) n r) small ltac:(lia)).
  lia.
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_2 : equation_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.mod_pos_bound (EquationSuffix cs (n-1) n r) small ltac:(lia)).
  lia.
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_3 : equation_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (suffix_step__modular_horner_and_rejection cs n n r) by lia.
  rewrite suffix_empty__root_enumeration_initialization.
  replace (Znth n cs 0 + 0 * r) with (Znth n cs 0) by ring.
  exact (proj2 (PreH21 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_4 : equation_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (suffix_step__modular_horner_and_rejection cs n n r) by lia.
  rewrite suffix_empty__root_enumeration_initialization.
  replace (Znth n cs 0 + 0 * r) with (Znth n cs 0) by ring.
  exact (proj2 (PreH21 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_5 : equation_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (suffix_step__modular_horner_and_rejection cs n n r) by lia.
  rewrite suffix_empty__root_enumeration_initialization.
  replace (Znth n cs 0 + 0 * r) with (Znth n cs 0) by ring.
  exact (proj2 (PreH21 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_6 : equation_entail_wit_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (suffix_step__modular_horner_and_rejection cs n n r) by lia.
  rewrite suffix_empty__root_enumeration_initialization.
  replace (Znth n cs 0 + 0 * r) with (Znth n cs 0) by ring.
  exact (proj2 (PreH21 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_6_split_goal_7 : equation_entail_wit_6_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (suffix_step__modular_horner_and_rejection cs n n r) by lia.
  rewrite suffix_empty__root_enumeration_initialization.
  replace (Znth n cs 0 + 0 * r) with (Znth n cs 0) by ring.
  exact (proj2 (PreH21 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_6 : equation_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_6.
  - Goal_apply proof_of_equation_entail_wit_6_split_goal_7.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_1 : equation_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.mod_pos_bound (EquationSuffix cs (degree-1) n r) small ltac:(lia)).
  lia.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_2 : equation_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.mod_pos_bound (EquationSuffix cs (degree-1) n r) small ltac:(lia)).
  lia.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_3 : equation_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros j Hj. apply PreH21. lia.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_4 : equation_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros j Hj. apply PreH21. lia.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_5 : equation_entail_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros j Hj. apply PreH21. lia.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_6 : equation_entail_wit_7_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros j Hj. apply PreH21. lia.
Qed.

Lemma proof_of_equation_entail_wit_7_split_goal_7 : equation_entail_wit_7_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros j Hj. apply PreH21. lia.
Qed.

Lemma proof_of_equation_entail_wit_7 : equation_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_6.
  - Goal_apply proof_of_equation_entail_wit_7_split_goal_7.
Qed.

Lemma proof_of_equation_entail_wit_8_1_split_goal_1 : equation_entail_wit_8_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia).
 assert (Hcl : Zlength cl=101) by (rewrite Zlength_replace_Znth in PreH5; exact PreH5).
 assert (Hdegree : degree = -1) by lia. subst degree.
 assert (Hlen : Zlength cs=n+1) by (destruct PreH13 as [_ [_ [HL _]]]; exact HL).
 assert (Hroot : EquationPolynomial cs r mod small=0).
 { rewrite suffix_polynomial__modular_horner_and_rejection in PreH37 by exact Hlen. lia. }
 rewrite root_prefix_update__modular_root_classes by lia.
 apply classes_append__modular_root_classes; assumption.
Qed.

Lemma proof_of_equation_entail_wit_8_1_split_goal_2 : equation_entail_wit_8_1_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia).
 assert (Hcl : Zlength cl=101) by (rewrite Zlength_replace_Znth in PreH5; exact PreH5).
 assert (Hdegree : degree = -1) by lia. subst degree.
 assert (Hlen : Zlength cs=n+1) by (destruct PreH13 as [_ [_ [HL _]]]; exact HL).
 assert (Hroot : EquationPolynomial cs r mod small=0).
 { rewrite suffix_polynomial__modular_horner_and_rejection in PreH37 by exact Hlen. lia. }
 pose proof (classes_append__modular_root_classes cs small r
  (sublist 0 class_count cl) PreH31 PreH26 Hroot) as [HM HE].
 assert (Hrp : r+1<=small).
 { rewrite PreH25 in PreH32. pose proof (Z.le_min_r m (small-1)). lia. }
 assert (Htop : Znth n cs 0 mod small <> 0).
 { intro Hz. apply PreH17.
   apply (proj2 (Z.rem_divide (Znth n cs 0) small ltac:(lia))).
   apply (proj1 (Z.mod_divide (Znth n cs 0) small ltac:(lia))). exact Hz. }
 pose proof (polynomial_roots_bound__modular_root_classes cs n small
   (sublist 0 class_count cl ++ (r::nil)) PreH16 Hlen ltac:(lia) Htop
   (mono_NoDup__modular_root_classes _ HM)
   ltac:(intros x Hin; apply HE in Hin; destruct Hin as [HB HZ]; split; [lia|exact HZ])) as HB.
 rewrite Zlength_app, Zlength_cons, Zlength_nil, Zlength_sublist in HB by lia. lia.
Qed.

Lemma proof_of_equation_entail_wit_8_1 : equation_entail_wit_8_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_8_1_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_8_1_split_goal_2.
Qed.

Lemma proof_of_equation_entail_wit_8_2_split_goal_1 : equation_entail_wit_8_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia).
 assert (Hdegree : degree = -1) by lia. subst degree.
 assert (Hlen : Zlength cs=n+1) by (destruct PreH13 as [_ [_ [HL _]]]; exact HL).
 rewrite suffix_polynomial__modular_horner_and_rejection in PreH37 by exact Hlen.
 apply classes_skip__modular_root_classes; [exact PreH31|lia].
Qed.

Lemma proof_of_equation_entail_wit_8_2 : equation_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_8_2_split_goal_1.
Qed.

Lemma proof_of_equation_entail_wit_9_split_goal_1 : equation_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (EquationBlockRoots cs m 0 (sublist 0 class_count cl) 0 nil).
  split; [apply mono_inc_nil|]. intros x. simpl. split; [tauto|].
  intros [Hx [Heq [Hbase | [k [Hk Hxk]]]]]; lia.
Qed.

Lemma proof_of_equation_entail_wit_9_split_goal_2 : equation_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply Z.mod_0_l; lia.
Qed.

Lemma proof_of_equation_entail_wit_9_split_goal_3 : equation_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (limit+1) with r by lia; exact PreH30.
Qed.

Lemma proof_of_equation_entail_wit_9 : equation_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_9_split_goal_3.
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_1 : equation_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with | |- Z.modulo ?a ?p < _ => exact (proj2 (Z.mod_pos_bound a p ltac:(lia))) | |- 0 <= Z.modulo ?a ?p => exact (proj1 (Z.mod_pos_bound a p ltac:(lia))) end.
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_2 : equation_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with | |- Z.modulo ?a ?p < _ => exact (proj2 (Z.mod_pos_bound a p ltac:(lia))) | |- 0 <= Z.modulo ?a ?p => exact (proj1 (Z.mod_pos_bound a p ltac:(lia))) end.
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_3 : equation_entail_wit_11_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hlen : Zlength (sublist 0 class_count cl) = class_count).
 { rewrite Zlength_sublist by lia. lia. }
 assert (Hnth : Znth j (sublist 0 class_count cl) 0 = Znth j cl 0).
 { rewrite Znth_sublist by lia. replace (j+0) with j by lia. reflexivity. }
 pose proof (class_nonneg__root_candidate_entry cs small (limit+1)
   (sublist 0 class_count cl) j PreH28 ltac:(lia)) as Hnonneg.
 rewrite Hnth in Hnonneg. pose proof (block_frontier_count__large_horner cs m base
   (sublist 0 class_count cl) j (sublist 0 count out)
   small (limit+1) PreH28 PreH40 ltac:(lia) ltac:(rewrite Hnth; lia)) as Hcount.
 rewrite Hnth in Hcount. rewrite Zlength_sublist in Hcount by lia. lia.
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_4 : equation_entail_wit_11_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hlen : Zlength (sublist 0 class_count cl) = class_count).
 { rewrite Zlength_sublist by lia. lia. }
 assert (Hnth : Znth j (sublist 0 class_count cl) 0 = Znth j cl 0).
 { rewrite Znth_sublist by lia. replace (j+0) with j by lia. reflexivity. }
 pose proof (class_nonneg__root_candidate_entry cs small (limit+1)
   (sublist 0 class_count cl) j PreH28 ltac:(lia)) as Hnonneg.
 rewrite Hnth in Hnonneg.
 lia.
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_5 : equation_entail_wit_11_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_6 : equation_entail_wit_11_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_7 : equation_entail_wit_11_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_8 : equation_entail_wit_11_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_9 : equation_entail_wit_11_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_10 : equation_entail_wit_11_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11_split_goal_11 : equation_entail_wit_11_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite leading_suffix__root_candidate_entry by lia.
  apply (proj2 (PreH24 n ltac:(lia))).
Qed.

Lemma proof_of_equation_entail_wit_11 : equation_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_6.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_7.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_8.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_9.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_10.
  - Goal_apply proof_of_equation_entail_wit_11_split_goal_11.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_1 : equation_entail_wit_12_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 match goal with | |- Z.modulo ?a ?p < _ => exact (proj2 (Z.mod_pos_bound a p ltac:(lia))) | |- 0 <= Z.modulo ?a ?p => exact (proj1 (Z.mod_pos_bound a p ltac:(lia))) end.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_2 : equation_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with | |- Z.modulo ?a ?p < _ => exact (proj2 (Z.mod_pos_bound a p ltac:(lia))) | |- 0 <= Z.modulo ?a ?p => exact (proj1 (Z.mod_pos_bound a p ltac:(lia))) end.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_3 : equation_entail_wit_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_4 : equation_entail_wit_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_5 : equation_entail_wit_12_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_6 : equation_entail_wit_12_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_7 : equation_entail_wit_12_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_8 : equation_entail_wit_12_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12_split_goal_9 : equation_entail_wit_12_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply horner_cast__modular_horner; try lia; try assumption.
  intros k Hk. apply PreH22. lia.
Qed.

Lemma proof_of_equation_entail_wit_12 : equation_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_6.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_7.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_8.
  - Goal_apply proof_of_equation_entail_wit_12_split_goal_9.
Qed.

Lemma proof_of_equation_entail_wit_13_1_split_goal_1 : equation_entail_wit_13_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (block_skip_tail__root_block_control cs m base (sublist 0 class_count cl) j class_count).
  - exact (proj1 PreH27).
  - rewrite Zlength_sublist by lia. lia.
  - lia.
  - rewrite Znth_sublist by lia. replace (j+0) with j by lia. exact PreH6.
  - exact PreH39.
Qed.

Lemma proof_of_equation_entail_wit_13_1 : equation_entail_wit_13_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_13_1_split_goal_1.
Qed.

Lemma proof_of_equation_entail_wit_13_2_split_goal_1 : equation_entail_wit_13_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH5 as Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  rewrite PreH5.
  rewrite prefix_write__root_append by lia.
  eapply block_append_root__block_append with (x:=x).
  - exact PreH44.
  - exact (proj1 PreH32).
  - intros root Hr. apply (proj2 PreH32) in Hr. lia.
  - rewrite Zlength_sublist by lia. lia.
  - rewrite Znth_sublist0 by lia. exact PreH46.
  - lia.
  - apply (proj1 PreH9). lia.
Qed.

Lemma proof_of_equation_entail_wit_13_2_split_goal_2 : equation_entail_wit_13_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_equation_entail_wit_13_2_split_goal_3 : equation_entail_wit_13_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH5. rewrite <- PreH31. exact PreH32.
Qed.

Lemma proof_of_equation_entail_wit_13_2_split_goal_4 : equation_entail_wit_13_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite PreH5; lia.
Qed.

Lemma proof_of_equation_entail_wit_13_2_split_goal_5 : equation_entail_wit_13_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite PreH5; lia.
Qed.

Lemma proof_of_equation_entail_wit_13_2_split_goal_6 : equation_entail_wit_13_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite PreH5; lia.
Qed.

Lemma proof_of_equation_entail_wit_13_2 : equation_entail_wit_13_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_13_2_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_13_2_split_goal_2.
  - Goal_apply proof_of_equation_entail_wit_13_2_split_goal_3.
  - Goal_apply proof_of_equation_entail_wit_13_2_split_goal_4.
  - Goal_apply proof_of_equation_entail_wit_13_2_split_goal_5.
  - Goal_apply proof_of_equation_entail_wit_13_2_split_goal_6.
Qed.

Lemma proof_of_equation_entail_wit_13_3_split_goal_1 : equation_entail_wit_13_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply block_skip_root__root_block_control with (x:=x).
  - exact PreH44.
  - rewrite Znth_sublist0 by lia. exact PreH46.
  - intro Hzero. apply (proj2 PreH9) in Hzero. lia.
Qed.

Lemma proof_of_equation_entail_wit_13_3 : equation_entail_wit_13_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_13_3_split_goal_1.
Qed.

Lemma proof_of_equation_entail_wit_13_4_split_goal_1 : equation_entail_wit_13_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply block_skip_one__root_block_control.
  - right. rewrite Znth_sublist by lia. replace (j+0) with j by lia.
    rewrite <- PreH41. intro Hroot.
    assert (Hdegree : degree = -1) by lia.
    rewrite Hdegree, (suffix_polynomial__modular_horner_and_rejection cs n x) in PreH49.
    + rewrite Hroot, Z.mod_0_l in PreH49 by lia. contradiction.
    + exact (proj1 (proj2 (proj2 PreH13))).
  - exact PreH39.
Qed.

Lemma proof_of_equation_entail_wit_13_4 : equation_entail_wit_13_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_13_4_split_goal_1.
Qed.

Lemma proof_of_equation_entail_wit_13_5_split_goal_1 : equation_entail_wit_13_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply block_skip_one__root_block_control.
  - left. rewrite Znth_sublist by lia. replace (j+0) with j by lia. exact PreH6.
  - exact PreH40.
Qed.

Lemma proof_of_equation_entail_wit_13_5 : equation_entail_wit_13_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_13_5_split_goal_1.
Qed.

Lemma proof_of_equation_entail_wit_14_split_goal_1 : equation_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply block_advance__root_block_control; try lia.
  - rewrite <- Z.rem_mod_nonneg by lia. exact PreH31.
  - rewrite <- PreH25. exact PreH26.
  - replace (Zlength (sublist 0 class_count cl)) with j by (rewrite Zlength_sublist by lia; lia).
    exact PreH38.
Qed.

Lemma proof_of_equation_entail_wit_14_split_goal_2 : equation_entail_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg in PreH31 by lia.
  rewrite Z.add_mod by lia. rewrite PreH31, Z.mod_same by lia.
  apply Z.mod_0_l; lia.
Qed.

Lemma proof_of_equation_entail_wit_14 : equation_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_entail_wit_14_split_goal_1.
  - Goal_apply proof_of_equation_entail_wit_14_split_goal_2.
Qed.

Lemma proof_of_equation_return_wit_1_split_goal_1 : equation_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (block_result__final_result cs m base small
    (sublist 0 class_count cl) out count).
  - exact PreH1.
  - lia.
  - lia.
  - rewrite <- PreH25. exact PreH26.
  - exact PreH34.
  - left. lia.
Qed.

Lemma proof_of_equation_return_wit_1 : equation_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_equation_return_wit_2_split_goal_1 : equation_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (block_result__final_result cs m base small
    (sublist 0 class_count cl) out count).
  - exact PreH1.
  - lia.
  - lia.
  - rewrite <- PreH26. exact PreH27.
  - exact PreH35.
  - right. rewrite PreH6. apply sublist_nil; lia.
Qed.

Lemma proof_of_equation_return_wit_2 : equation_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_equation_partial_solve_wit_2_pure_split_goal_1 : equation_partial_solve_wit_2_pure_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite <- He. assumption.
Qed.

Lemma proof_of_equation_partial_solve_wit_2_pure_split_goal_2 : equation_partial_solve_wit_2_pure_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite <- He. match goal with H : EquationFastPre cs n m |- _ => destruct H as [_ [_ [_ [_ Hnz]]]] end. apply Z.abs_pos. assumption.
Qed.

Lemma proof_of_equation_partial_solve_wit_2_pure_split_goal_3 : equation_partial_solve_wit_2_pure_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite <- He. apply (fast_bound__coefficient_setup cs n m n); [assumption|lia].
Qed.

Lemma proof_of_equation_partial_solve_wit_2_pure : equation_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_equation_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_equation_partial_solve_wit_2_pure_split_goal_3.
Qed.

Lemma proof_of_equation_partial_solve_wit_4_pure_split_goal_1 : equation_partial_solve_wit_4_pure_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite <- He. assumption.
Qed.

Lemma proof_of_equation_partial_solve_wit_4_pure_split_goal_2 : equation_partial_solve_wit_4_pure_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite <- He. match goal with H : EquationFastPre cs n m |- _ => destruct H as [_ [_ [_ [_ Hnz]]]] end. apply Z.abs_pos. assumption.
Qed.

Lemma proof_of_equation_partial_solve_wit_4_pure_split_goal_3 : equation_partial_solve_wit_4_pure_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || assumption).
 dump_pre_spatial.
 pose proof (object_decode__coefficient_setup bds blen bsign (Znth n cs 0) ltac:(assumption)) as He.
 rewrite <- He. apply (fast_bound__coefficient_setup cs n m n); [assumption|lia].
Qed.

Lemma proof_of_equation_partial_solve_wit_4_pure : equation_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_equation_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_equation_partial_solve_wit_4_pure_split_goal_3.
Qed.

Lemma proof_of_equation_partial_solve_wit_24_pure_split_goal_1 : equation_partial_solve_wit_24_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold EquationFastPre in *. intuition lia.
Qed.

Lemma proof_of_equation_partial_solve_wit_24_pure_split_goal_2 : equation_partial_solve_wit_24_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial. destruct PreH40 as [_ [_ [Hlen [Hall Hnz]]]].
  intros k Hk.
  pose proof (proj1 (Forall_Znth (fun a => Z.abs a <= 10^10000) 0 cs) Hall k ltac:(lia)) as Hb.
  apply Z.abs_le in Hb. exact Hb.
Qed.

Lemma proof_of_equation_partial_solve_wit_24_pure : equation_partial_solve_wit_24_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_equation_partial_solve_wit_24_pure_split_goal_1.
  - Goal_apply proof_of_equation_partial_solve_wit_24_pure_split_goal_2.
Qed.
