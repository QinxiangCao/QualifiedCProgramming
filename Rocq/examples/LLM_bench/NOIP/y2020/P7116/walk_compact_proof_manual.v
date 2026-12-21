Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SumLib Require Import ZRange.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7116 Require Import walk_compact_c_program walk_compact_goal.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7116 Require Import walk_compact_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7116.walk_compact_lib.
Local Open Scope sac.

Lemma proof_of_mod_power_entail_wit_1_split_goal_1 : mod_power_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Z.mul_1_l.
  pose proof (power_mod_bounds__modular_power b0 e0) as Hbound.
  apply Z.rem_small. lia.
Qed.

Lemma proof_of_mod_power_entail_wit_1 : mod_power_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mod_power_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_1 : mod_power_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (power_step_odd__modular_power answer base exponent) by assumption.
  exact PreH8.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_2 : mod_power_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (answer * base) 1000000007 ltac:(nia) ltac:(lia)) as Hbound.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_3 : mod_power_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (answer * base) 1000000007 ltac:(nia) ltac:(lia)) as Hbound.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_4 : mod_power_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (base * base) 1000000007 ltac:(nia) ltac:(lia)) as Hbound.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_5 : mod_power_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (base * base) 1000000007 ltac:(nia) ltac:(lia)) as Hbound.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_6 : mod_power_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (Z.quot_div_nonneg exponent 2) by lia.
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_7 : mod_power_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (Z.quot_div_nonneg exponent 2) by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1 : mod_power_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_7.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_1 : mod_power_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (power_step_even__modular_power answer base exponent) by assumption.
  exact PreH8.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_2 : mod_power_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (base * base) 1000000007 ltac:(nia) ltac:(lia)) as Hbound.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_3 : mod_power_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (Z.rem_bound_pos (base * base) 1000000007 ltac:(nia) ltac:(lia)) as Hbound.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_4 : mod_power_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (Z.quot_div_nonneg exponent 2) by lia.
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_5 : mod_power_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (Z.quot_div_nonneg exponent 2) by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2 : mod_power_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_mod_power_return_wit_1_split_goal_1 : mod_power_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst exponent.
  unfold power_mod at 1 in PreH7.
  rewrite Z.pow_0_r in PreH7.
  change (Z.rem (answer * 1) 1000000007 = power_mod b0 e0) in PreH7.
  rewrite Z.mul_1_r in PreH7.
  rewrite Z.rem_small in PreH7 by lia.
  exact PreH7.
Qed.

Lemma proof_of_mod_power_return_wit_1 : mod_power_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mod_power_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sum_products_safety_wit_29_split_goal_1 : sum_products_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (PreH10 j (conj PreH14 PreH1)) as [[[Hc_low Hc_high] Hb_low] Hb_high].
  dump_pre_spatial.
  clear - Hc_low Hc_high Hb_low Hb_high PreH3 PreH4 PreH12 PreH13.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_29_split_goal_2 : sum_products_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (PreH10 j (conj PreH14 PreH1)) as [[[Hc_low Hc_high] Hb_low] Hb_high].
  dump_pre_spatial.
  clear - Hc_low Hc_high Hb_low Hb_high PreH3 PreH4 PreH12 PreH13.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_29 : sum_products_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_30_split_goal_1 : sum_products_safety_wit_30_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (PreH10 j (conj PreH14 PreH1)) as [[[Hc_low Hc_high] Hb_low] Hb_high].
  dump_pre_spatial.
  clear - Hc_low Hc_high Hb_low Hb_high PreH3 PreH4 PreH12 PreH13.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_30_split_goal_2 : sum_products_safety_wit_30_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (PreH10 j (conj PreH14 PreH1)) as [[[Hc_low Hc_high] Hb_low] Hb_high].
  dump_pre_spatial.
  clear - Hc_low Hc_high Hb_low Hb_high PreH3 PreH4 PreH12 PreH13.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_30 : sum_products_safety_wit_30.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_30_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_30_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_36_split_goal_1 : sum_products_safety_wit_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (Znth j cs 0 - Znth j bs 0 * t)) as Hrem.
  dump_pre_spatial.
  clear - PreH20 PreH21 Hrem.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_36_split_goal_2 : sum_products_safety_wit_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (Znth j cs 0 - Znth j bs 0 * t)) as Hrem.
  dump_pre_spatial.
  clear - PreH20 PreH21 Hrem.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_36 : sum_products_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_39_split_goal_1 : sum_products_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (Znth j cs 0 - Znth j bs 0 * t)) as Hrem.
  dump_pre_spatial.
  clear - PreH20 PreH21 Hrem.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_39_split_goal_2 : sum_products_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (Znth j cs 0 - Znth j bs 0 * t)) as Hrem.
  dump_pre_spatial.
  clear - PreH20 PreH21 Hrem.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_39 : sum_products_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_61_split_goal_1 : sum_products_safety_wit_61_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  destruct (PreH24 i (conj PreH21 (Z.le_refl i))) as [Hp _].
  dump_pre_spatial.
  clear - PreH1 PreH5 PreH6 PreH20 PreH21 Hp.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_61_split_goal_2 : sum_products_safety_wit_61_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  destruct (PreH24 i (conj PreH21 (Z.le_refl i))) as [Hp _].
  dump_pre_spatial.
  clear - PreH1 PreH5 PreH6 PreH20 PreH21 Hp.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_61 : sum_products_safety_wit_61.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_61_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_61_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_68_split_goal_1 : sum_products_safety_wit_68_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  destruct (PreH25 (i + 1) ltac:(clear - PreH23; lia)) as [Hs _].
  dump_pre_spatial.
  clear - PreH1 PreH5 PreH6 PreH21 PreH23 Hs.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_68_split_goal_2 : sum_products_safety_wit_68_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  destruct (PreH25 (i + 1) ltac:(clear - PreH23; lia)) as [Hs _].
  dump_pre_spatial.
  clear - PreH1 PreH5 PreH6 PreH21 PreH23 Hs.
  nia.
Qed.

Lemma proof_of_sum_products_safety_wit_68 : sum_products_safety_wit_68.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_68_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_68_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_76_split_goal_1 : sum_products_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  destruct (PreH22 (i+1) ltac:(lia)) as [Hs Es].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R1 Hs) as [B2 R2].
  dump_pre_spatial. clear - B2. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_76_split_goal_2 : sum_products_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  destruct (PreH22 (i+1) ltac:(lia)) as [Hs Es].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R1 Hs) as [B2 R2].
  dump_pre_spatial. clear - B2. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_76 : sum_products_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_79_split_goal_1 : sum_products_safety_wit_79_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  dump_pre_spatial. clear - B1. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_79_split_goal_2 : sum_products_safety_wit_79_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  dump_pre_spatial. clear - B1. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_79 : sum_products_safety_wit_79.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_79_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_79_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_84_split_goal_1 : sum_products_safety_wit_84_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  destruct (PreH22 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH11 i ltac:(lia)) as [Hf _].
  destruct (PreH11 (degree-i) ltac:(lia)) as [Hg _].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R1 Hs) as [B2 R2].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R2 Hf) as [B3 R3].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R3 Hg) as [B4 R4].
  dump_pre_spatial. clear - B4. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_84_split_goal_2 : sum_products_safety_wit_84_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  destruct (PreH22 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH11 i ltac:(lia)) as [Hf _].
  destruct (PreH11 (degree-i) ltac:(lia)) as [Hg _].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R1 Hs) as [B2 R2].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R2 Hf) as [B3 R3].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R3 Hg) as [B4 R4].
  dump_pre_spatial. clear - B4. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_84 : sum_products_safety_wit_84.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_84_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_84_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_87_split_goal_1 : sum_products_safety_wit_87_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  destruct (PreH22 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH11 i ltac:(lia)) as [Hf _].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R1 Hs) as [B2 R2].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R2 Hf) as [B3 R3].
  dump_pre_spatial. clear - B3. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_87_split_goal_2 : sum_products_safety_wit_87_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH18 i ltac:(lia)) as [Hv Ev].
  destruct (PreH20 i ltac:(lia)) as [Hp Ep].
  destruct (PreH22 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH11 i ltac:(lia)) as [Hf _].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ Hv Hp) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R1 Hs) as [B2 R2].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ _ R2 Hf) as [B3 R3].
  dump_pre_spatial. clear - B3. lia.
Qed.

Lemma proof_of_sum_products_safety_wit_87 : sum_products_safety_wit_87.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_87_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_87_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_95_split_goal_1 : sum_products_safety_wit_95_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (((((Znth i vs 0 * Znth i ps 0) % 1000000007 * Znth (i + 1) ss 0) % 1000000007 * Znth i fi 0) % 1000000007) * Znth (degree - i) fi 0)) as Hterm.
  dump_pre_spatial.
  clear - PreH27 PreH28 Hterm.
  lia.
Qed.

Lemma proof_of_sum_products_safety_wit_95_split_goal_2 : sum_products_safety_wit_95_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (((((Znth i vs 0 * Znth i ps 0) % 1000000007 * Znth (i + 1) ss 0) % 1000000007 * Znth i fi 0) % 1000000007) * Znth (degree - i) fi 0)) as Hterm.
  dump_pre_spatial.
  clear - PreH27 PreH28 Hterm.
  lia.
Qed.

Lemma proof_of_sum_products_safety_wit_95 : sum_products_safety_wit_95.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_95_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_95_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_96_split_goal_1 : sum_products_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (((((Znth i vs 0 * Znth i ps 0) % 1000000007 * Znth (i + 1) ss 0) % 1000000007 * Znth i fi 0) % 1000000007) * Znth (degree - i) fi 0)) as Hterm.
  dump_pre_spatial.
  clear - PreH27 PreH28 Hterm.
  lia.
Qed.

Lemma proof_of_sum_products_safety_wit_96_split_goal_2 : sum_products_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (((((Znth i vs 0 * Znth i ps 0) % 1000000007 * Znth (i + 1) ss 0) % 1000000007 * Znth i fi 0) % 1000000007) * Znth (degree - i) fi 0)) as Hterm.
  dump_pre_spatial.
  clear - PreH27 PreH28 Hterm.
  lia.
Qed.

Lemma proof_of_sum_products_safety_wit_96 : sum_products_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_96_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_96_split_goal_2.
Qed.

Lemma proof_of_sum_products_safety_wit_100_split_goal_1 : sum_products_safety_wit_100_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (((((Znth i vs 0 * Znth i ps 0) % 1000000007 * Znth (i + 1) ss 0) % 1000000007 * Znth i fi 0) % 1000000007) * Znth (degree - i) fi 0)) as Hterm.
  dump_pre_spatial.
  clear - PreH27 PreH28 Hterm.
  lia.
Qed.

Lemma proof_of_sum_products_safety_wit_100_split_goal_2 : sum_products_safety_wit_100_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof (rem_range__modular_product_safety (((((Znth i vs 0 * Znth i ps 0) % 1000000007 * Znth (i + 1) ss 0) % 1000000007 * Znth i fi 0) % 1000000007) * Znth (degree - i) fi 0)) as Hterm.
  dump_pre_spatial.
  clear - PreH27 PreH28 Hterm.
  lia.
Qed.

Lemma proof_of_sum_products_safety_wit_100 : sum_products_safety_wit_100.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_safety_wit_100_split_goal_1.
  - Goal_apply proof_of_sum_products_safety_wit_100_split_goal_2.
Qed.

Lemma proof_of_sum_products_entail_wit_1_split_goal_1 : sum_products_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || reflexivity || assumption).
  Unshelve. all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_1_split_goal_2 : sum_products_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || reflexivity || assumption).
  Unshelve. all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_1_split_goal_3 : sum_products_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || reflexivity || assumption).
  Unshelve. all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_1 : sum_products_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_2_1_split_goal_1 : sum_products_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_sum_products_entail_wit_2_1_split_goal_2 : sum_products_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_sum_products_entail_wit_2_1_split_goal_3 : sum_products_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_sum_products_entail_wit_2_1 : sum_products_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_2_2 : sum_products_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hv : vz = 12) by lia. rewrite Hv in *. clear Hv.
  Exists vs (ps ++ (0 :: nil)) (ss ++ (0 :: nil)) 12.
  rewrite !Int64Array.undef_seg_empty.
  split_pure_spatial.
  - cancel (Int64Array.full constant 10 cs).
    cancel (Int64Array.full decrease 10 bs).
    cancel (Int64Array.full &( "factorial_inverse" ) (k + 2) fi).
    cancel (Int64Array.undef_seg &( "factorial_inverse" ) (k + 2) 13).
    cancel (Int64Array.seg &( "values" ) 0 12 vs).
    cancel (Int64Array.seg &( "prefix" ) 0 13 (ps ++ (0 :: nil))).
    cancel (Int64Array.seg &( "suffix" ) 0 13 (ss ++ (0 :: nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_sum_products_entail_wit_3 : sum_products_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst vz z.
  Exists vs ps ss.
  rewrite !Int64Array.undef_seg_empty.
  split_pure_spatial.
  - unfold Int64Array.full, Int64Array.seg, indexed_full.
    cancel (Int64Array.full constant 10 cs).
    cancel (Int64Array.full decrease 10 bs).
    cancel (Int64Array.full &( "factorial_inverse" ) (k + 2) fi).
    cancel (Int64Array.undef_seg &( "factorial_inverse" ) (k + 2) 13).
    cancel (Int64Array.seg &( "values" ) 0 12 vs).
    cancel (Int64Array.seg &( "prefix" ) 0 13 ps).
    cancel (Int64Array.seg &( "suffix" ) 0 13 ss).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + reflexivity.
Qed.

Lemma proof_of_sum_products_entail_wit_4_split_goal_1 : sum_products_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || reflexivity || assumption).
  Unshelve. all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_4 : sum_products_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sum_products_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_sum_products_entail_wit_5_1_split_goal_1 : sum_products_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ef : Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007+1000000007 = mod_normalize (Znth j cs 0-Znth j bs 0*t)).
  { apply (proj1 (signed_residue_normalize__affine_products (Znth j cs 0-Znth j bs 0*t))). exact PreH1. }
  pose proof (product_update__affine_products cs bs t j product
    (Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007+1000000007) PreH15 PreH22 Ef) as E.
  exact E.
Qed.

Lemma proof_of_sum_products_entail_wit_5_1_split_goal_2 : sum_products_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ef : Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007+1000000007 = mod_normalize (Znth j cs 0-Znth j bs 0*t)).
  { apply (proj1 (signed_residue_normalize__affine_products (Znth j cs 0-Znth j bs 0*t))). exact PreH1. }
  pose proof (product_update__affine_products cs bs t j product
    (Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007+1000000007) PreH15 PreH22 Ef) as E.
  rewrite E. pose proof (normalize_bounds__affine_products (affine_product cs bs t (j+1))). lia.
Qed.

Lemma proof_of_sum_products_entail_wit_5_1_split_goal_3 : sum_products_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ef : Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007+1000000007 = mod_normalize (Znth j cs 0-Znth j bs 0*t)).
  { apply (proj1 (signed_residue_normalize__affine_products (Znth j cs 0-Znth j bs 0*t))). exact PreH1. }
  pose proof (product_update__affine_products cs bs t j product
    (Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007+1000000007) PreH15 PreH22 Ef) as E.
  rewrite E. pose proof (normalize_bounds__affine_products (affine_product cs bs t (j+1))). lia.
Qed.

Lemma proof_of_sum_products_entail_wit_5_1 : sum_products_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_5_1_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_5_2_split_goal_1 : sum_products_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ef : Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007 = mod_normalize (Znth j cs 0-Znth j bs 0*t)).
  { apply (proj2 (signed_residue_normalize__affine_products (Znth j cs 0-Znth j bs 0*t))). lia. }
  pose proof (product_update__affine_products cs bs t j product
    (Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007) PreH15 PreH22 Ef) as E.
  exact E.
Qed.

Lemma proof_of_sum_products_entail_wit_5_2_split_goal_2 : sum_products_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ef : Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007 = mod_normalize (Znth j cs 0-Znth j bs 0*t)).
  { apply (proj2 (signed_residue_normalize__affine_products (Znth j cs 0-Znth j bs 0*t))). lia. }
  pose proof (product_update__affine_products cs bs t j product
    (Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007) PreH15 PreH22 Ef) as E.
  rewrite E. pose proof (normalize_bounds__affine_products (affine_product cs bs t (j+1))). lia.
Qed.

Lemma proof_of_sum_products_entail_wit_5_2_split_goal_3 : sum_products_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ef : Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007 = mod_normalize (Znth j cs 0-Znth j bs 0*t)).
  { apply (proj2 (signed_residue_normalize__affine_products (Znth j cs 0-Znth j bs 0*t))). lia. }
  pose proof (product_update__affine_products cs bs t j product
    (Z.rem (Znth j cs 0-Znth j bs 0*t) 1000000007) PreH15 PreH22 Ef) as E.
  rewrite E. pose proof (normalize_bounds__affine_products (affine_product cs bs t (j+1))). lia.
Qed.

Lemma proof_of_sum_products_entail_wit_5_2 : sum_products_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_5_2_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_6_split_goal_1 : sum_products_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  assert (E : Z.rem (total+product) 1000000007 = mod_normalize (affine_sum cs bs k t)).
  { apply sum_update__affine_products; [exact PreH12|exact PreH18|].
    rewrite <- Ej. exact PreH21. }  destruct (Z.eq_dec a t) as [Ea|Ea].
  - subst a. rewrite Znth_replace_Znth_Same by lia.
    rewrite E. pose proof (normalize_bounds__affine_products (affine_sum cs bs k t)).
    repeat split; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH25. lia.
Qed.

Lemma proof_of_sum_products_entail_wit_6_split_goal_2 : sum_products_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite Zlength_replace_Znth; exact PreH22.
Qed.

Lemma proof_of_sum_products_entail_wit_6_split_goal_3 : sum_products_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  assert (E : Z.rem (total+product) 1000000007 = mod_normalize (affine_sum cs bs k t)).
  { apply sum_update__affine_products; [exact PreH12|exact PreH18|].
    rewrite <- Ej. exact PreH21. }
  replace (t+1-1) with t by lia. exact E.
Qed.

Lemma proof_of_sum_products_entail_wit_6_split_goal_4 : sum_products_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  assert (E : Z.rem (total+product) 1000000007 = mod_normalize (affine_sum cs bs k t)).
  { apply sum_update__affine_products; [exact PreH12|exact PreH18|].
    rewrite <- Ej. exact PreH21. }
  rewrite E. pose proof (normalize_bounds__affine_products (affine_sum cs bs k t)). lia.
Qed.

Lemma proof_of_sum_products_entail_wit_6_split_goal_5 : sum_products_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  assert (E : Z.rem (total+product) 1000000007 = mod_normalize (affine_sum cs bs k t)).
  { apply sum_update__affine_products; [exact PreH12|exact PreH18|].
    rewrite <- Ej. exact PreH21. }
  rewrite E. pose proof (normalize_bounds__affine_products (affine_sum cs bs k t)). lia.
Qed.

Lemma proof_of_sum_products_entail_wit_6 : sum_products_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_sum_products_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_sum_products_entail_wit_6_split_goal_5.
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_1 : sum_products_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: intros.
  all: assert (a = 0) by lia.
  all: subst a.
  all: rewrite Znth_replace_Znth_Same by lia.
  all: unfold interpolation_product, SumLib.ZRange.Zrange.
  all: cbn.
  all: split; [lia | reflexivity].
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_2 : sum_products_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_3 : sum_products_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Znth_replace_Znth_Same by lia.
  all: reflexivity.
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_4 : sum_products_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: intros.
  all: pose proof (PreH21 a ltac:(lia)) as Hsample.
  all: destruct Hsample as [[Heq Hlo] Hhi].
  all: split; [split; assumption | assumption].
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_5 : sum_products_entail_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_6 : sum_products_entail_wit_7_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_7_split_goal_7 : sum_products_entail_wit_7_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: replace (k + 1) with (t - 1) by lia.
  all: exact PreH17.
Qed.

Lemma proof_of_sum_products_entail_wit_7 : sum_products_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_4.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_5.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_6.
  - Goal_apply proof_of_sum_products_entail_wit_7_split_goal_7.
Qed.

Lemma proof_of_sum_products_entail_wit_8_split_goal_1 : sum_products_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec a (i+1)) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by lia.
    destruct (PreH24 i ltac:(lia)) as [[Hlo Hhi] Heq].
    split; [apply Z.rem_bound_pos; nia|].
    assert (Hstep : interpolation_product last 0 (i+1) =
        interpolation_product last 0 i * (last-i)).
    { unfold interpolation_product. rewrite range_snoc__affine_products by lia.
      rewrite map_app. cbn [map]. apply fold_mul_snoc__affine_products. }
    pose proof (interpolation_product_nonneg__interpolation_signed_steps last 0 i ltac:(lia)) as Hnonneg.
    rewrite Hstep.
    rewrite !Z.rem_mod_nonneg by nia.
    rewrite Heq, Z.rem_mod_nonneg by lia.
    apply Z.mul_mod_idemp_l. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH24. lia.
Qed.

Lemma proof_of_sum_products_entail_wit_8_split_goal_2 : sum_products_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_8_split_goal_3 : sum_products_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_8 : sum_products_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_8_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_9_split_goal_1 : sum_products_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: intros.
  all: assert (a = degree + 1) by lia.
  all: subst a.
  all: rewrite PreH19.
  all: unfold interpolation_product, SumLib.ZRange.Zrange.
  all: rewrite Z.sub_diag.
  all: cbn.
  all: split; [lia | reflexivity].
Qed.

Lemma proof_of_sum_products_entail_wit_9_split_goal_2 : sum_products_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: intros.
  all: apply PreH24; lia.
Qed.

Lemma proof_of_sum_products_entail_wit_9 : sum_products_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_9_split_goal_2.
Qed.

Lemma proof_of_sum_products_entail_wit_10_split_goal_1 : sum_products_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec a i) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by lia.
    destruct (PreH25 (i+1) ltac:(lia)) as [[Hlo Hhi] Heq].
    split; [apply Z.rem_bound_pos; nia|].
    assert (Hstep : interpolation_product last i (degree+1) =
        interpolation_product last (i+1) (degree+1) * (last-i)).
    { unfold interpolation_product, Zrange.
      replace (Z.to_nat (degree+1-i)) with (S (Z.to_nat (degree+1-(i+1)))) by lia.
      cbn [Zrange_aux map fold_right]. ring. }
    pose proof (interpolation_product_nonneg__interpolation_signed_steps last (i+1) (degree+1) ltac:(lia)) as Hnonneg.
    rewrite Hstep.
    rewrite !Z.rem_mod_nonneg by nia.
    rewrite Heq, Z.rem_mod_nonneg by lia.
    apply Z.mul_mod_idemp_l. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH25. lia.
Qed.

Lemma proof_of_sum_products_entail_wit_10_split_goal_2 : sum_products_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_10_split_goal_3 : sum_products_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_sum_products_entail_wit_10 : sum_products_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_10_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_11_split_goal_1 : sum_products_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold interpolation_sum, SumLib.ZRange.Zrange, mod_normalize.
  all: reflexivity.
Qed.

Lemma proof_of_sum_products_entail_wit_11_split_goal_2 : sum_products_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: intros.
  all: apply PreH25; lia.
Qed.

Lemma proof_of_sum_products_entail_wit_11 : sum_products_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_11_split_goal_2.
Qed.

Lemma proof_of_sum_products_entail_wit_12_1_split_goal_1 : sum_products_entail_wit_12_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst degree.
  destruct (PreH19 i ltac:(lia)) as [Hv Ev].
  destruct (PreH21 i ltac:(lia)) as [Hp Ep].
  destruct (PreH23 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH12 i ltac:(lia)) as [Hf _].
  destruct (PreH12 (k+1-i) ltac:(lia)) as [Hg _].
  pose proof (interpolation_term_residue__interpolation_signed_steps
    vs fi (k+1) last i (Znth i ps 0) (Znth (i+1) ss 0)
    ltac:(lia) PreH24 Hv Hp Hs Hf Hg Ep Es) as [Bt Et].
  assert (Epar : Z.even (k+1-i) = false).
  { rewrite Zeven_mod.
    rewrite <- (Z.rem_mod_nonneg (k+1-i) 2 ltac:(lia) ltac:(lia)).
    destruct (Zeq_bool (Z.rem (k+1-i) 2) 0) eqn:EZ; [|reflexivity]. exfalso. apply PreH1. apply Zeq_bool_eq. exact EZ. }
  rewrite Epar in Et.
  pose proof (interpolation_odd_sub__interpolation_signed_steps
    (interpolation_sum vs fi (k+1) last i) answer _
    ltac:(lia) Bt PreH29) as [EA BA].
  rewrite interpolation_sum_step__interpolation_signed_steps by lia. unfold mod_normalize. rewrite Et. exact EA.
Qed.

Lemma proof_of_sum_products_entail_wit_12_1_split_goal_2 : sum_products_entail_wit_12_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst degree.
  destruct (PreH19 i ltac:(lia)) as [Hv Ev].
  destruct (PreH21 i ltac:(lia)) as [Hp Ep].
  destruct (PreH23 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH12 i ltac:(lia)) as [Hf _].
  destruct (PreH12 (k+1-i) ltac:(lia)) as [Hg _].
  pose proof (interpolation_term_residue__interpolation_signed_steps
    vs fi (k+1) last i (Znth i ps 0) (Znth (i+1) ss 0)
    ltac:(lia) PreH24 Hv Hp Hs Hf Hg Ep Es) as [Bt Et].
  assert (Epar : Z.even (k+1-i) = false).
  { rewrite Zeven_mod.
    rewrite <- (Z.rem_mod_nonneg (k+1-i) 2 ltac:(lia) ltac:(lia)).
    destruct (Zeq_bool (Z.rem (k+1-i) 2) 0) eqn:EZ; [|reflexivity]. exfalso. apply PreH1. apply Zeq_bool_eq. exact EZ. }
  rewrite Epar in Et.
  pose proof (interpolation_odd_sub__interpolation_signed_steps
    (interpolation_sum vs fi (k+1) last i) answer _
    ltac:(lia) Bt PreH29) as [EA BA].
  lia.
Qed.

Lemma proof_of_sum_products_entail_wit_12_1_split_goal_3 : sum_products_entail_wit_12_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst degree.
  destruct (PreH19 i ltac:(lia)) as [Hv Ev].
  destruct (PreH21 i ltac:(lia)) as [Hp Ep].
  destruct (PreH23 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH12 i ltac:(lia)) as [Hf _].
  destruct (PreH12 (k+1-i) ltac:(lia)) as [Hg _].
  pose proof (interpolation_term_residue__interpolation_signed_steps
    vs fi (k+1) last i (Znth i ps 0) (Znth (i+1) ss 0)
    ltac:(lia) PreH24 Hv Hp Hs Hf Hg Ep Es) as [Bt Et].
  assert (Epar : Z.even (k+1-i) = false).
  { rewrite Zeven_mod.
    rewrite <- (Z.rem_mod_nonneg (k+1-i) 2 ltac:(lia) ltac:(lia)).
    destruct (Zeq_bool (Z.rem (k+1-i) 2) 0) eqn:EZ; [|reflexivity]. exfalso. apply PreH1. apply Zeq_bool_eq. exact EZ. }
  rewrite Epar in Et.
  pose proof (interpolation_odd_sub__interpolation_signed_steps
    (interpolation_sum vs fi (k+1) last i) answer _
    ltac:(lia) Bt PreH29) as [EA BA].
  lia.
Qed.

Lemma proof_of_sum_products_entail_wit_12_1 : sum_products_entail_wit_12_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_12_1_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_12_1_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_12_1_split_goal_3.
Qed.

Lemma proof_of_sum_products_entail_wit_12_2_split_goal_1 : sum_products_entail_wit_12_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst degree.
  destruct (PreH19 i ltac:(lia)) as [Hv Ev].
  destruct (PreH21 i ltac:(lia)) as [Hp Ep].
  destruct (PreH23 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH12 i ltac:(lia)) as [Hf _].
  destruct (PreH12 (k+1-i) ltac:(lia)) as [Hg _].
  pose proof (interpolation_term_residue__interpolation_signed_steps
    vs fi (k+1) last i (Znth i ps 0) (Znth (i+1) ss 0)
    ltac:(lia) PreH24 Hv Hp Hs Hf Hg Ep Es) as [Bt Et].
  assert (Epar : Z.even (k+1-i) = true).
  { rewrite Zeven_mod.
    rewrite <- (Z.rem_mod_nonneg (k+1-i) 2 ltac:(lia) ltac:(lia)).
    apply (proj1 (Zeq_is_eq_bool (Z.rem (k+1-i) 2) 0)). exact PreH1. }
  rewrite Epar in Et.
  pose proof (interpolation_even_add__interpolation_signed_steps
    (interpolation_sum vs fi (k+1) last i) answer _
    ltac:(lia) Bt PreH29) as [EA BA].
  rewrite interpolation_sum_step__interpolation_signed_steps by lia. unfold mod_normalize. rewrite Et. exact EA.
Qed.

Lemma proof_of_sum_products_entail_wit_12_2_split_goal_2 : sum_products_entail_wit_12_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst degree.
  destruct (PreH19 i ltac:(lia)) as [Hv Ev].
  destruct (PreH21 i ltac:(lia)) as [Hp Ep].
  destruct (PreH23 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH12 i ltac:(lia)) as [Hf _].
  destruct (PreH12 (k+1-i) ltac:(lia)) as [Hg _].
  pose proof (interpolation_term_residue__interpolation_signed_steps
    vs fi (k+1) last i (Znth i ps 0) (Znth (i+1) ss 0)
    ltac:(lia) PreH24 Hv Hp Hs Hf Hg Ep Es) as [Bt Et].
  assert (Epar : Z.even (k+1-i) = true).
  { rewrite Zeven_mod.
    rewrite <- (Z.rem_mod_nonneg (k+1-i) 2 ltac:(lia) ltac:(lia)).
    apply (proj1 (Zeq_is_eq_bool (Z.rem (k+1-i) 2) 0)). exact PreH1. }
  rewrite Epar in Et.
  pose proof (interpolation_even_add__interpolation_signed_steps
    (interpolation_sum vs fi (k+1) last i) answer _
    ltac:(lia) Bt PreH29) as [EA BA].
  lia.
Qed.

Lemma proof_of_sum_products_entail_wit_12_2_split_goal_3 : sum_products_entail_wit_12_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst degree.
  destruct (PreH19 i ltac:(lia)) as [Hv Ev].
  destruct (PreH21 i ltac:(lia)) as [Hp Ep].
  destruct (PreH23 (i+1) ltac:(lia)) as [Hs Es].
  destruct (PreH12 i ltac:(lia)) as [Hf _].
  destruct (PreH12 (k+1-i) ltac:(lia)) as [Hg _].
  pose proof (interpolation_term_residue__interpolation_signed_steps
    vs fi (k+1) last i (Znth i ps 0) (Znth (i+1) ss 0)
    ltac:(lia) PreH24 Hv Hp Hs Hf Hg Ep Es) as [Bt Et].
  assert (Epar : Z.even (k+1-i) = true).
  { rewrite Zeven_mod.
    rewrite <- (Z.rem_mod_nonneg (k+1-i) 2 ltac:(lia) ltac:(lia)).
    apply (proj1 (Zeq_is_eq_bool (Z.rem (k+1-i) 2) 0)). exact PreH1. }
  rewrite Epar in Et.
  pose proof (interpolation_even_add__interpolation_signed_steps
    (interpolation_sum vs fi (k+1) last i) answer _
    ltac:(lia) Bt PreH29) as [EA BA].
  lia.
Qed.

Lemma proof_of_sum_products_entail_wit_12_2 : sum_products_entail_wit_12_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_entail_wit_12_2_split_goal_1.
  - Goal_apply proof_of_sum_products_entail_wit_12_2_split_goal_2.
  - Goal_apply proof_of_sum_products_entail_wit_12_2_split_goal_3.
Qed.

Lemma proof_of_sum_products_return_wit_1_split_goal_1 : sum_products_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=degree+1) by lia.
  rewrite PreH28, Hi.
  apply (affine_sum_interpolation__affine_interpolation cs bs vs fi k degree last).
  - lia.
  - exact PreH4.
  - lia.
  - exact PreH11.
  - intros a Ha. exact (proj2 (PreH18 a Ha)).
Qed.

Lemma proof_of_sum_products_return_wit_1 : sum_products_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sum_products_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sum_products_return_wit_2_split_goal_1 : sum_products_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hsample : 0 <= last /\ last < t) by
    (clear - PreH1 PreH2 PreH6; lia).
  pose proof (PreH21 last Hsample) as [[Heq Hlo] Hhi].
  exact Heq.
Qed.

Lemma proof_of_sum_products_return_wit_2_split_goal_2 : sum_products_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hsample : 0 <= last /\ last < t) by
    (clear - PreH1 PreH2 PreH6; lia).
  pose proof (PreH21 last Hsample) as [[Heq Hlo] Hhi].
  exact Hhi.
Qed.

Lemma proof_of_sum_products_return_wit_2_split_goal_3 : sum_products_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hsample : 0 <= last /\ last < t) by
    (clear - PreH1 PreH2 PreH6; lia).
  pose proof (PreH21 last Hsample) as [[Heq Hlo] Hhi].
  exact Hlo.
Qed.

Lemma proof_of_sum_products_return_wit_2 : sum_products_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sum_products_return_wit_2_split_goal_1.
  - Goal_apply proof_of_sum_products_return_wit_2_split_goal_2.
  - Goal_apply proof_of_sum_products_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_total_steps_safety_wit_9_split_goal_1 : total_steps_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH5 PreH10 PreH11 PreH1.
  pose proof (PreH10 i (conj PreH11 PreH1)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  clear - Hdim_lo Hdim_hi PreH5.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_9_split_goal_2 : total_steps_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH5 PreH10 PreH11 PreH1.
  pose proof (PreH10 i (conj PreH11 PreH1)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  clear - Hdim_lo Hdim_hi PreH5.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_9 : total_steps_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_11_split_goal_1 : total_steps_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH2 PreH4 PreH9 PreH10 PreH11 PreH12 PreH13 PreH18.
  pose proof (PreH9 i (conj PreH10 PreH11)) as Hinput.
  unfold WalkExtrema in PreH18.
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [Hposition [Hlow [Hhigh [Htrajectory Hattained]]]].
  pose proof (Htrajectory i ltac:(lia)) as Hcurrent.
  rewrite <- Hposition in Hcurrent.
  destruct Hinput as [Hdimension Hmovement].
  destruct Hmovement as [Hmovement | Hmovement];
    clear - PreH2 PreH11 Hlow Hhigh Hcurrent Hmovement; lia.
Qed.

Lemma proof_of_total_steps_safety_wit_11_split_goal_2 : total_steps_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH2 PreH4 PreH9 PreH10 PreH11 PreH12 PreH13 PreH18.
  pose proof (PreH9 i (conj PreH10 PreH11)) as Hinput.
  unfold WalkExtrema in PreH18.
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [Hposition [Hlow [Hhigh [Htrajectory Hattained]]]].
  pose proof (Htrajectory i ltac:(lia)) as Hcurrent.
  rewrite <- Hposition in Hcurrent.
  destruct Hinput as [Hdimension Hmovement].
  destruct Hmovement as [Hmovement | Hmovement];
    clear - PreH2 PreH11 Hlow Hhigh Hcurrent Hmovement; lia.
Qed.

Lemma proof_of_total_steps_safety_wit_11 : total_steps_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_24_split_goal_1 : total_steps_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 j ltac:(lia)) as HX.
  destruct HX as [_ [[Hlo Hlo0] [[Hhi0 Hhi] _]]].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_total_steps_safety_wit_24_split_goal_2 : total_steps_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 j ltac:(lia)) as HX.
  destruct HX as [_ [[Hlo Hlo0] [[Hhi0 Hhi] _]]].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_total_steps_safety_wit_24 : total_steps_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_25_split_goal_1 : total_steps_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 j ltac:(lia)) as HX.
  destruct HX as [_ [[Hlo Hlo0] [[Hhi0 Hhi] _]]].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_total_steps_safety_wit_25_split_goal_2 : total_steps_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 j ltac:(lia)) as HX.
  destruct HX as [_ [[Hlo Hlo0] [[Hhi0 Hhi] _]]].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_total_steps_safety_wit_25 : total_steps_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_74_split_goal_1 : total_steps_safety_wit_74_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH1 PreH5 PreH36; lia).
  pose proof (PreH9 j (conj PreH36 PreH1)) as Hwidth.
  pose proof (PreH29 j Hj) as Hext.
  destruct Hext as [_ [Hlow [Hhigh _]]].
  dump_pre_spatial.
  clear - Hwidth Hlow Hhigh PreH3 PreH31.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_74_split_goal_2 : total_steps_safety_wit_74_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH1 PreH5 PreH36; lia).
  pose proof (PreH9 j (conj PreH36 PreH1)) as Hwidth.
  pose proof (PreH29 j Hj) as Hext.
  destruct Hext as [_ [Hlow [Hhigh _]]].
  dump_pre_spatial.
  clear - Hwidth Hlow Hhigh PreH3 PreH31.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_74 : total_steps_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_75_split_goal_1 : total_steps_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH1 PreH5 PreH36; lia).
  pose proof (PreH29 j Hj) as Hext.
  destruct Hext as [_ [Hlow [Hhigh _]]].
  dump_pre_spatial.
  clear - Hlow Hhigh PreH3 PreH31.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_75_split_goal_2 : total_steps_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH1 PreH5 PreH36; lia).
  pose proof (PreH29 j Hj) as Hext.
  destruct Hext as [_ [Hlow [Hhigh _]]].
  dump_pre_spatial.
  clear - Hlow Hhigh PreH3 PreH31.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_75 : total_steps_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_79_split_goal_1 : total_steps_safety_wit_79_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH2 PreH6 PreH37; lia).
  pose proof (PreH10 j (conj PreH37 PreH2)) as Hwidth.
  pose proof (PreH30 j Hj) as Hext.
  destruct Hext as [_ [[Hlow Hlow0] [[Hhigh0 Hhigh] _]]].
  dump_pre_spatial.
  clear - Hwidth Hlow0 Hhigh0 PreH1 PreH41 PreH42.
  nia.
Qed.

Lemma proof_of_total_steps_safety_wit_79_split_goal_2 : total_steps_safety_wit_79_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH2 PreH6 PreH37; lia).
  pose proof (PreH10 j (conj PreH37 PreH2)) as Hwidth.
  pose proof (PreH30 j Hj) as Hext.
  destruct Hext as [_ [[Hlow Hlow0] [[Hhigh0 Hhigh] _]]].
  dump_pre_spatial.
  clear - Hwidth Hlow0 Hhigh0 PreH1 PreH41 PreH42.
  nia.
Qed.

Lemma proof_of_total_steps_safety_wit_79 : total_steps_safety_wit_79.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_79_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_79_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_85_split_goal_1 : total_steps_safety_wit_85_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_85_split_goal_2 : total_steps_safety_wit_85_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_85 : total_steps_safety_wit_85.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_85_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_85_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_86_split_goal_1 : total_steps_safety_wit_86_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_86_split_goal_2 : total_steps_safety_wit_86_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_86 : total_steps_safety_wit_86.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_86_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_86_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_87_split_goal_1 : total_steps_safety_wit_87_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_87_split_goal_2 : total_steps_safety_wit_87_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_87 : total_steps_safety_wit_87.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_87_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_87_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_88_split_goal_1 : total_steps_safety_wit_88_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_88_split_goal_2 : total_steps_safety_wit_88_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH38 PreH7 PreH3; lia).
  assert (Hn : 0 <= n) by (clear - PreH4; lia).
  pose proof (PreH16 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH31 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH4 PreH5 PreH32 PreH33.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_88 : total_steps_safety_wit_88.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_88_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_88_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_95_split_goal_1 : total_steps_safety_wit_95_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_95_split_goal_2 : total_steps_safety_wit_95_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_95 : total_steps_safety_wit_95.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_95_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_95_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_96_split_goal_1 : total_steps_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_96_split_goal_2 : total_steps_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_96 : total_steps_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_96_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_96_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_97_split_goal_1 : total_steps_safety_wit_97_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_97_split_goal_2 : total_steps_safety_wit_97_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_97 : total_steps_safety_wit_97.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_97_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_97_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_98_split_goal_1 : total_steps_safety_wit_98_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_98_split_goal_2 : total_steps_safety_wit_98_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Hj : 0 <= j < 10) by (clear - PreH39 PreH8 PreH4; lia).
  assert (Hn : 0 <= n) by (clear - PreH5; lia).
  pose proof (PreH17 j Hj) as Hfull.
  destruct Hfull as [Hpos [Hlow [Hhigh [Hrange Hrest]]]].
  specialize (Hrange n (conj Hn (Z.le_refl n))).
  rewrite <- Hpos in Hrange.
  pose proof (PreH32 j Hj) as Hprefix.
  destruct Hprefix as [_ [Hpl [Hph Htail]]].
  dump_pre_spatial.
  clear - Hlow Hhigh Hrange Hpl Hph PreH5 PreH6 PreH33 PreH34.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_98 : total_steps_safety_wit_98.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_98_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_98_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_109_split_goal_1 : total_steps_safety_wit_109_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_109_split_goal_2 : total_steps_safety_wit_109_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_109 : total_steps_safety_wit_109.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_109_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_109_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_110_split_goal_1 : total_steps_safety_wit_110_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_110_split_goal_2 : total_steps_safety_wit_110_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_110 : total_steps_safety_wit_110.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_110_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_110_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_111_split_goal_1 : total_steps_safety_wit_111_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_111_split_goal_2 : total_steps_safety_wit_111_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_111 : total_steps_safety_wit_111.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_111_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_111_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_112_split_goal_1 : total_steps_safety_wit_112_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_112_split_goal_2 : total_steps_safety_wit_112_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_112 : total_steps_safety_wit_112.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_112_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_112_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_113_split_goal_1 : total_steps_safety_wit_113_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_113_split_goal_2 : total_steps_safety_wit_113_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_113 : total_steps_safety_wit_113.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_113_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_113_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_114_split_goal_1 : total_steps_safety_wit_114_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_114_split_goal_2 : total_steps_safety_wit_114_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_114 : total_steps_safety_wit_114.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_114_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_114_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_115_split_goal_1 : total_steps_safety_wit_115_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_115_split_goal_2 : total_steps_safety_wit_115_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_115 : total_steps_safety_wit_115.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_115_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_115_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_116_split_goal_1 : total_steps_safety_wit_116_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_116_split_goal_2 : total_steps_safety_wit_116_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_116 : total_steps_safety_wit_116.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_116_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_116_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_117_split_goal_1 : total_steps_safety_wit_117_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_117_split_goal_2 : total_steps_safety_wit_117_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_117 : total_steps_safety_wit_117.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_117_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_117_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_118_split_goal_1 : total_steps_safety_wit_118_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_118_split_goal_2 : total_steps_safety_wit_118_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_118 : total_steps_safety_wit_118.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_118_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_118_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_119_split_goal_1 : total_steps_safety_wit_119_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_119_split_goal_2 : total_steps_safety_wit_119_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_119 : total_steps_safety_wit_119.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_119_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_119_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_120_split_goal_1 : total_steps_safety_wit_120_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_120_split_goal_2 : total_steps_safety_wit_120_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  clear - PreH5 PreH7 PreH9 PreH13 PreH18 PreH40.
  specialize (PreH13 j (conj PreH40 PreH5)).
  specialize (PreH18 j ltac:(lia)).
  destruct PreH18 as [_ [[Hlow_bound Hlow_zero] [[Hhigh_zero Hhigh_bound] _]]].
  clear - PreH7 PreH13 Hlow_bound Hlow_zero Hhigh_zero Hhigh_bound.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_120 : total_steps_safety_wit_120.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_120_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_120_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_121_split_goal_1 : total_steps_safety_wit_121_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [Hpl _]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hpl PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_121_split_goal_2 : total_steps_safety_wit_121_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [Hpl _]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hpl PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_121 : total_steps_safety_wit_121.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_121_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_121_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_122_split_goal_1 : total_steps_safety_wit_122_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_122_split_goal_2 : total_steps_safety_wit_122_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_122 : total_steps_safety_wit_122.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_122_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_122_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_123_split_goal_1 : total_steps_safety_wit_123_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_123_split_goal_2 : total_steps_safety_wit_123_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_123 : total_steps_safety_wit_123.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_123_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_123_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_124_split_goal_1 : total_steps_safety_wit_124_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [Hpl _]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hpl PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_124_split_goal_2 : total_steps_safety_wit_124_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [Hpl _]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hpl PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_124 : total_steps_safety_wit_124.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_124_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_124_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_125_split_goal_1 : total_steps_safety_wit_125_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_125_split_goal_2 : total_steps_safety_wit_125_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_125 : total_steps_safety_wit_125.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_125_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_125_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_126_split_goal_1 : total_steps_safety_wit_126_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_126_split_goal_2 : total_steps_safety_wit_126_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_126 : total_steps_safety_wit_126.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_126_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_126_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_127_split_goal_1 : total_steps_safety_wit_127_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [_ [Hph _]]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hph PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_127_split_goal_2 : total_steps_safety_wit_127_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [_ [Hph _]]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hph PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_127 : total_steps_safety_wit_127.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_127_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_127_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_128_split_goal_1 : total_steps_safety_wit_128_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_128_split_goal_2 : total_steps_safety_wit_128_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_128 : total_steps_safety_wit_128.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_128_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_128_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_129_split_goal_1 : total_steps_safety_wit_129_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_129_split_goal_2 : total_steps_safety_wit_129_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_129 : total_steps_safety_wit_129.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_129_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_129_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_130_split_goal_1 : total_steps_safety_wit_130_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [_ [Hph _]]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hph PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_130_split_goal_2 : total_steps_safety_wit_130_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  pose proof (Hbounds n ltac:(clear - PreH6; lia)) as Hd.
  rewrite <- Hdelta in Hd.
  pose proof (PreH33 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hprefix.
  destruct Hprefix as [_ [_ [Hph _]]].
  clear - Hlow Hhigh PreH7 Hwidth Hd Hph PreH34 PreH35.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_130 : total_steps_safety_wit_130.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_130_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_130_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_131_split_goal_1 : total_steps_safety_wit_131_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_131_split_goal_2 : total_steps_safety_wit_131_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH13 j (conj PreH40 PreH5)) as Hwidth.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7 Hwidth.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_131 : total_steps_safety_wit_131.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_131_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_131_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_132_split_goal_1 : total_steps_safety_wit_132_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_132_split_goal_2 : total_steps_safety_wit_132_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  pose proof (PreH18 j ltac:(clear - PreH40 PreH5 PreH9; lia)) as Hcycle.
  destruct Hcycle as [Hdelta [Hlow [Hhigh [Hbounds _]]]].
  clear - Hlow Hhigh PreH7.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_132 : total_steps_safety_wit_132.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_132_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_132_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_133_split_goal_1 : total_steps_safety_wit_133_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw2 Hlo0 Hhi0.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_133_split_goal_2 : total_steps_safety_wit_133_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw1 Hlo Hhi PreH6.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_133 : total_steps_safety_wit_133.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_133_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_133_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_134_split_goal_1 : total_steps_safety_wit_134_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw2 Hlo0 Hhi0.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_134_split_goal_2 : total_steps_safety_wit_134_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw1 Hlo Hhi PreH6.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_134 : total_steps_safety_wit_134.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_134_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_134_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_135_split_goal_1 : total_steps_safety_wit_135_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hlo Hhi PreH6.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_135_split_goal_2 : total_steps_safety_wit_135_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hlo0 Hhi0.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_135 : total_steps_safety_wit_135.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_135_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_135_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_136_split_goal_1 : total_steps_safety_wit_136_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw2 Hlo0 Hhi0.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_136_split_goal_2 : total_steps_safety_wit_136_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw1 Hlo Hhi PreH6.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_136 : total_steps_safety_wit_136.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_136_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_136_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_137_split_goal_1 : total_steps_safety_wit_137_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw2 Hlo0 Hhi0.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_137_split_goal_2 : total_steps_safety_wit_137_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  pose proof (PreH12 j (conj PreH39 PreH4)) as [Hw1 Hw2].
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hw1 Hlo Hhi PreH6.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_137 : total_steps_safety_wit_137.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_137_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_137_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_138_split_goal_1 : total_steps_safety_wit_138_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hlo Hhi PreH6.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_138_split_goal_2 : total_steps_safety_wit_138_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH17.
  specialize (PreH17 j (conj PreH39 (Z.lt_le_trans _ _ _ PreH4 PreH8))).
  destruct PreH17 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] Hrest]]].
  dump_pre_spatial.
  clear - Hlo0 Hhi0.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_138 : total_steps_safety_wit_138.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_138_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_138_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_159_split_goal_1 : total_steps_safety_wit_159_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH19.
  specialize (PreH19 j (conj PreH41 (Z.lt_le_trans _ _ _ PreH6 PreH10))).
  destruct PreH19 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] [Hrange Hrest]]]].
  specialize (Hrange n (conj (Z.le_trans _ _ _ (ltac:(lia) : 0 <= 1) PreH7) (Z.le_refl _))).
  rewrite <- Hd in Hrange.
  dump_pre_spatial.
  clear - Hrange Hlo PreH8.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_159 : total_steps_safety_wit_159.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_safety_wit_159_split_goal_1.
Qed.

Lemma proof_of_total_steps_safety_wit_160_split_goal_1 : total_steps_safety_wit_160_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH19.
  specialize (PreH19 j (conj PreH41 (Z.lt_le_trans _ _ _ PreH6 PreH10))).
  destruct PreH19 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] [Hrange Hrest]]]].
  specialize (Hrange n (conj (Z.le_trans _ _ _ (ltac:(lia) : 0 <= 1) PreH7) (Z.le_refl _))).
  rewrite <- Hd in Hrange.
  dump_pre_spatial.
  clear - Hrange Hlo PreH8.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_160 : total_steps_safety_wit_160.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_safety_wit_160_split_goal_1.
Qed.

Lemma proof_of_total_steps_safety_wit_161_split_goal_1 : total_steps_safety_wit_161_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH19.
  specialize (PreH19 j (conj PreH41 (Z.lt_le_trans _ _ _ PreH6 PreH10))).
  destruct PreH19 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] [Hrange Hrest]]]].
  specialize (Hrange n (conj (Z.le_trans _ _ _ (ltac:(lia) : 0 <= 1) PreH7) (Z.le_refl _))).
  rewrite <- Hd in Hrange.
  dump_pre_spatial.
  clear - Hrange Hlo PreH8.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_161 : total_steps_safety_wit_161.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_safety_wit_161_split_goal_1.
Qed.

Lemma proof_of_total_steps_safety_wit_162_split_goal_1 : total_steps_safety_wit_162_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  unfold WalkExtrema in PreH19.
  specialize (PreH19 j (conj PreH41 (Z.lt_le_trans _ _ _ PreH6 PreH10))).
  destruct PreH19 as [Hd [[Hlo Hlo0] [[Hhi0 Hhi] [Hrange Hrest]]]].
  specialize (Hrange n (conj (Z.le_trans _ _ _ (ltac:(lia) : 0 <= 1) PreH7) (Z.le_refl _))).
  rewrite <- Hd in Hrange.
  dump_pre_spatial.
  clear - Hrange Hlo PreH8.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_162 : total_steps_safety_wit_162.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_safety_wit_162_split_goal_1.
Qed.

Lemma proof_of_total_steps_safety_wit_184_split_goal_1 : total_steps_safety_wit_184_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_184_split_goal_2 : total_steps_safety_wit_184_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_184 : total_steps_safety_wit_184.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_184_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_184_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_187_split_goal_1 : total_steps_safety_wit_187_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_187_split_goal_2 : total_steps_safety_wit_187_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_187 : total_steps_safety_wit_187.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_187_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_187_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_190_split_goal_1 : total_steps_safety_wit_190_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh PreH3.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_190_split_goal_2 : total_steps_safety_wit_190_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_190 : total_steps_safety_wit_190.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_190_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_190_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_193_split_goal_1 : total_steps_safety_wit_193_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh PreH3.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_193_split_goal_2 : total_steps_safety_wit_193_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_193 : total_steps_safety_wit_193.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_193_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_193_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_196_split_goal_1 : total_steps_safety_wit_196_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_196_split_goal_2 : total_steps_safety_wit_196_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_196 : total_steps_safety_wit_196.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_196_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_196_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_199_split_goal_1 : total_steps_safety_wit_199_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_199_split_goal_2 : total_steps_safety_wit_199_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_199 : total_steps_safety_wit_199.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_199_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_199_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_202_split_goal_1 : total_steps_safety_wit_202_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh PreH3.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_202_split_goal_2 : total_steps_safety_wit_202_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_202 : total_steps_safety_wit_202.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_202_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_202_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_205_split_goal_1 : total_steps_safety_wit_205_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH7 PreH42 PreH11 PreH44; lia).
  pose proof (PreH15 j ltac:(clear - PreH7 PreH42; lia)) as [_ Hw].
  pose proof (PreH20 j ltac:(clear - PreH7 PreH42 PreH11; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh PreH3.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_205_split_goal_2 : total_steps_safety_wit_205_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_205 : total_steps_safety_wit_205.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_205_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_205_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_208_split_goal_1 : total_steps_safety_wit_208_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH6 PreH41 PreH10 PreH43; lia).
  pose proof (PreH14 j ltac:(clear - PreH6 PreH41; lia)) as [_ Hw].
  pose proof (PreH19 j ltac:(clear - PreH6 PreH41 PreH10; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_208_split_goal_2 : total_steps_safety_wit_208_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_208 : total_steps_safety_wit_208.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_208_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_208_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_211_split_goal_1 : total_steps_safety_wit_211_split_goal_1.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Same by (clear - PreH6 PreH41 PreH10 PreH43; lia).
  pose proof (PreH14 j ltac:(clear - PreH6 PreH41; lia)) as [_ Hw].
  pose proof (PreH19 j ltac:(clear - PreH6 PreH41 PreH10; lia)) as [_ [[_ Hl] [[Hh _] _]]].
  clear - Hw Hl Hh.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_211_split_goal_2 : total_steps_safety_wit_211_split_goal_2.
Proof.
  LLM_pre_process ltac:(clear - PreH1; lia).
Qed.

Lemma proof_of_total_steps_safety_wit_211 : total_steps_safety_wit_211.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_211_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_211_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_297_split_goal_1 : total_steps_safety_wit_297_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (try dump_pre_spatial; pose proof (Z.rem_bound_pos (answer+first_cycle) 1000000007 ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_total_steps_safety_wit_297_split_goal_2 : total_steps_safety_wit_297_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (try dump_pre_spatial; pose proof (Z.rem_bound_pos (answer+first_cycle) 1000000007 ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_total_steps_safety_wit_297 : total_steps_safety_wit_297.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_297_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_297_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_299_split_goal_1 : total_steps_safety_wit_299_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH8 PreH13 PreH33 PreH38.
  pose proof (PreH13 r (conj PreH33 PreH38)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  clear - Hdim_lo Hdim_hi PreH8.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_299_split_goal_2 : total_steps_safety_wit_299_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH8 PreH13 PreH33 PreH38.
  pose proof (PreH13 r (conj PreH33 PreH38)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  clear - Hdim_lo Hdim_hi PreH8.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_299 : total_steps_safety_wit_299.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_299_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_299_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_301_split_goal_1 : total_steps_safety_wit_301_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH5 PreH10 PreH30 PreH35.
  pose proof (PreH10 r (conj PreH30 PreH35)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  clear - Hdim_lo Hdim_hi PreH5.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_301_split_goal_2 : total_steps_safety_wit_301_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH5 PreH10 PreH30 PreH35.
  pose proof (PreH10 r (conj PreH30 PreH35)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  clear - Hdim_lo Hdim_hi PreH5.
  lia.
Qed.

Lemma proof_of_total_steps_safety_wit_301 : total_steps_safety_wit_301.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_301_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_301_split_goal_2.
Qed.

Lemma proof_of_total_steps_safety_wit_303_split_goal_1 : total_steps_safety_wit_303_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH2 PreH4 PreH9 PreH28 PreH29 PreH30 PreH31 PreH32.
  pose proof (PreH9 r (conj PreH29 PreH30)) as Hinput.
  unfold WalkExtrema in PreH28.
  specialize (PreH28 j ltac:(lia)).
  destruct PreH28 as [Hposition [Hlow [Hhigh [Htrajectory Hattained]]]].
  pose proof (Htrajectory r ltac:(lia)) as Hcurrent.
  rewrite <- Hposition in Hcurrent.
  destruct Hinput as [Hdimension Hmovement].
  destruct Hmovement as [Hmovement | Hmovement];
    clear - PreH2 PreH30 Hlow Hhigh Hcurrent Hmovement; lia.
Qed.

Lemma proof_of_total_steps_safety_wit_303_split_goal_2 : total_steps_safety_wit_303_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  clear - PreH2 PreH4 PreH9 PreH28 PreH29 PreH30 PreH31 PreH32.
  pose proof (PreH9 r (conj PreH29 PreH30)) as Hinput.
  unfold WalkExtrema in PreH28.
  specialize (PreH28 j ltac:(lia)).
  destruct PreH28 as [Hposition [Hlow [Hhigh [Htrajectory Hattained]]]].
  pose proof (Htrajectory r ltac:(lia)) as Hcurrent.
  rewrite <- Hposition in Hcurrent.
  destruct Hinput as [Hdimension Hmovement].
  destruct Hmovement as [Hmovement | Hmovement];
    clear - PreH2 PreH30 Hlow Hhigh Hcurrent Hmovement; lia.
Qed.

Lemma proof_of_total_steps_safety_wit_303 : total_steps_safety_wit_303.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_safety_wit_303_split_goal_1.
  - Goal_apply proof_of_total_steps_safety_wit_303_split_goal_2.
Qed.

Lemma proof_of_total_steps_entail_wit_1_split_goal_1 : total_steps_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_total_steps_entail_wit_1_split_goal_2 : total_steps_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_total_steps_entail_wit_1_split_goal_3 : total_steps_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_total_steps_entail_wit_1_split_goal_4 : total_steps_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_total_steps_entail_wit_1 : total_steps_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_total_steps_entail_wit_2_split_goal_1 : total_steps_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  destruct (Z_lt_dec a j).
  - rewrite !app_Znth1 by lia. apply PreH16. lia.
  - assert (a = j) by lia. subst a.
    rewrite !app_Znth2 by lia.
    replace (j - Zlength dd) with 0 by lia.
    replace (j - Zlength ll) with 0 by lia.
    replace (j - Zlength hh) with 0 by lia.
    rewrite !Znth0_cons. auto.
Qed.

Lemma proof_of_total_steps_entail_wit_2_split_goal_2 : total_steps_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_2_split_goal_3 : total_steps_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_2_split_goal_4 : total_steps_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_2 : total_steps_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_total_steps_entail_wit_3 : total_steps_entail_wit_3.
Proof.
  LLM_pre_process ltac:(assumption || reflexivity).
  assert (Hj : j = 10) by lia; rewrite Hj in *.
  Exists dd ll hh.
  try rewrite !Int64Array.undef_seg_empty.
  split_pure_spatial.
  - cancel (Int64Array.full width k ws).
    cancel (IntArray.full dimension n ds).
    cancel (IntArray.full movement n ms).
    sep_apply_l_atomic (Int64Array.seg_to_full (&( "delta" )) 0 10 dd).
    sep_apply_l_atomic (Int64Array.seg_to_full (&( "low" )) 0 10 ll).
    sep_apply_l_atomic (Int64Array.seg_to_full (&( "high" )) 0 10 hh).
    rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r.
    cancel (Int64Array.full (&( "delta" )) 10 dd).
    cancel (Int64Array.full (&( "low" )) 10 ll).
    cancel (Int64Array.full (&( "high" )) 10 hh).
    cancel (Int64Array.undef_full (&( "factorial_inverse" )) 13).
  - repeat lazymatch goal with | |- _ |-- (_ && _) => apply _derivable1_andp_intros end; dump_pre_spatial.
    all: try assumption; try lia.
    all: apply walk_zero_extrema__total_array_initialization; exact PreH16.
Qed.

Lemma proof_of_total_steps_entail_wit_4_split_goal_1 : total_steps_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH10 i ltac:(lia)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_4_split_goal_2 : total_steps_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH10 i ltac:(lia)) as Hinput.
  destruct Hinput as [[Hdim_lo Hdim_hi] Hmovement].
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_4 : total_steps_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_total_steps_entail_wit_5_1_split_goal_1 : total_steps_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 i ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n i 10 dd ll hh j).
  - lia.
  - lia.
  - exact PreH16.
  - exact HM.
  - exact PreH17.
  - exact PreH20.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_5_1_split_goal_2 : total_steps_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_1_split_goal_3 : total_steps_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_1_split_goal_4 : total_steps_entail_wit_5_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_1 : total_steps_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_5_1_split_goal_4.
Qed.

Lemma proof_of_total_steps_entail_wit_5_2_split_goal_1 : total_steps_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 i ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n i 10 dd ll hh j).
  - lia.
  - lia.
  - exact PreH16.
  - exact HM.
  - exact PreH17.
  - exact PreH20.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_5_2_split_goal_2 : total_steps_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_2_split_goal_3 : total_steps_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_2 : total_steps_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_5_2_split_goal_3.
Qed.

Lemma proof_of_total_steps_entail_wit_5_3_split_goal_1 : total_steps_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 i ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n i 10 dd ll hh j).
  - lia.
  - lia.
  - exact PreH16.
  - exact HM.
  - exact PreH17.
  - exact PreH20.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_5_3_split_goal_2 : total_steps_entail_wit_5_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_3_split_goal_3 : total_steps_entail_wit_5_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_3 : total_steps_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_5_3_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_5_3_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_5_3_split_goal_3.
Qed.

Lemma proof_of_total_steps_entail_wit_5_4_split_goal_1 : total_steps_entail_wit_5_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 i ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n i 10 dd ll hh j).
  - lia.
  - lia.
  - exact PreH16.
  - exact HM.
  - exact PreH17.
  - exact PreH20.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH20 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B i ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_5_4_split_goal_2 : total_steps_entail_wit_5_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_5_4 : total_steps_entail_wit_5_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_5_4_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_5_4_split_goal_2.
Qed.

Lemma proof_of_total_steps_entail_wit_6_split_goal_1 : total_steps_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WalkFlags. repeat split; try reflexivity; intros; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_6_split_goal_2 : total_steps_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i=n) by lia. subst i. exact PreH16.
Qed.

Lemma proof_of_total_steps_entail_wit_6 : total_steps_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_total_steps_entail_wit_7_1_split_goal_1 : total_steps_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_flags_next__flag_prefix_progress; [exact PreH16 | exact PreH22 | |];
    split; intros; try tauto; try lia.
Qed.

Lemma proof_of_total_steps_entail_wit_7_1 : total_steps_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_entail_wit_7_1_split_goal_1.
Qed.

Lemma proof_of_total_steps_entail_wit_7_2_split_goal_1 : total_steps_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_flags_next__flag_prefix_progress; [exact PreH16 | exact PreH22 | |];
    split; intros; try tauto; try lia.
Qed.

Lemma proof_of_total_steps_entail_wit_7_2 : total_steps_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_entail_wit_7_2_split_goal_1.
Qed.

Lemma proof_of_total_steps_entail_wit_7_3_split_goal_1 : total_steps_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_flags_next__flag_prefix_progress; [exact PreH16 | exact PreH22 | |];
    split; intros; try tauto; try lia.
Qed.

Lemma proof_of_total_steps_entail_wit_7_3 : total_steps_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_entail_wit_7_3_split_goal_1.
Qed.

Lemma proof_of_total_steps_entail_wit_7_4_split_goal_1 : total_steps_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_flags_next__flag_prefix_progress; [exact PreH16 | exact PreH22 | |];
    split; intros; try tauto; try lia.
Qed.

Lemma proof_of_total_steps_entail_wit_7_4 : total_steps_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_entail_wit_7_4_split_goal_1.
Qed.

Lemma proof_of_total_steps_entail_wit_8_1 : total_steps_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  subst j.
  Exists dd ll hh (1 :: nil).
  split_pure_spatial.
  - rewrite (Int64Array.full_unfold _ 1 nil 1).
    rewrite (Int64Array.seg_empty _ 1 1).
    entailer_with ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial;
      first [assumption | reflexivity | lia |
        exact factorial_inverse_singleton__factorial_inverses].
  Unshelve.
  all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_8_2 : total_steps_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  subst j.
  Exists dd ll hh (1 :: nil).
  split_pure_spatial.
  - rewrite (Int64Array.full_unfold _ 1 nil 1).
    rewrite (Int64Array.seg_empty _ 1 1).
    entailer_with ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial;
      first [assumption | reflexivity | lia |
        exact factorial_inverse_singleton__factorial_inverses].
  Unshelve.
  all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_9_split_goal_1 : total_steps_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply factorial_inverse_append__factorial_inverses; try eassumption; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_9_split_goal_2 : total_steps_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i+1-1) with i by lia.
  rewrite (factorial_current_step__factorial_inverses i factorial) by (try assumption; lia).
  symmetry. apply Z.rem_small.
  pose proof (small_factorial_step__factorial_inverses i ltac:(lia)) as [_ [Bi _]]. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_9_split_goal_3 : total_steps_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos (factorial*i) 1000000007 ltac:(nia) ltac:(lia)). lia.
Qed.

Lemma proof_of_total_steps_entail_wit_9_split_goal_4 : total_steps_entail_wit_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos (factorial*i) 1000000007 ltac:(nia) ltac:(lia)). lia.
Qed.

Lemma proof_of_total_steps_entail_wit_9_split_goal_5 : total_steps_entail_wit_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_9 : total_steps_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_9_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_9_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_9_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_10 : total_steps_entail_wit_10.
Proof.
  LLM_pre_process ltac:(assumption || reflexivity).
  (* i 是阶乘逆元初始化循环退出时的下标。 *)
  assert (Hi : i = k + 2) by lia. rewrite Hi in *.
  replace (k + 2 - 1) with (k + 1) in * by lia.
  Exists dd ll hh fi (@nil Z) (@nil Z) (@nil Z).
  sep_apply_l_atomic (Int64Array.undef_full_to_undef_seg (&( "position" )) 10).
  sep_apply_l_atomic (Int64Array.undef_full_to_undef_seg (&( "prefix_low" )) 10).
  sep_apply_l_atomic (Int64Array.undef_full_to_undef_seg (&( "prefix_high" )) 10).
  rewrite (Int64Array.seg_empty (&( "position" )) 0 0).
  rewrite (Int64Array.seg_empty (&( "prefix_low" )) 0 0).
  rewrite (Int64Array.seg_empty (&( "prefix_high" )) 0 0).
  split_pure_spatial.
  -
    cancel (Int64Array.full width k ws).
    cancel (IntArray.full dimension n ds).
    cancel (IntArray.full movement n ms).
    cancel (Int64Array.full (&( "delta" )) 10 dd).
    cancel (Int64Array.full (&( "low" )) 10 ll).
    cancel (Int64Array.full (&( "high" )) 10 hh).
    cancel (Int64Array.full (&( "factorial_inverse" )) (k + 2) fi).
    cancel (Int64Array.undef_seg (&( "factorial_inverse" )) (k + 2) 13).
    cancel (Int64Array.undef_seg (&( "position" )) 0 10).
    cancel (Int64Array.undef_seg (&( "prefix_low" )) 0 10).
    cancel (Int64Array.undef_seg (&( "prefix_high" )) 0 10).
  - repeat lazymatch goal with | |- _ |-- (_ && _) => apply _derivable1_andp_intros end; dump_pre_spatial; try assumption; try reflexivity; try lia.
    all: intros; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_11_split_goal_1 : total_steps_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
  destruct (Z_lt_dec a j).
  - rewrite !app_Znth1 by lia. apply PreH31. lia.
  - assert (a = j) by lia. subst a.
    rewrite !app_Znth2 by lia.
    replace (j - Zlength pp) with 0 by lia.
    replace (j - Zlength pl) with 0 by lia.
    replace (j - Zlength ph) with 0 by lia.
    rewrite !Znth0_cons. auto.
Qed.

Lemma proof_of_total_steps_entail_wit_11_split_goal_2 : total_steps_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_11_split_goal_3 : total_steps_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_11_split_goal_4 : total_steps_entail_wit_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_11 : total_steps_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_11_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_11_split_goal_4.
Qed.

Lemma proof_of_total_steps_entail_wit_12 : total_steps_entail_wit_12.
Proof.
  LLM_pre_process ltac:(assumption || reflexivity).
  (* j 是三个零前缀数组的已初始化长度。 *)
  assert (Hj : j = 10) by lia. rewrite Hj in *.
  Exists dd ll hh fi pp pl ph.
  rewrite (Int64Array.undef_seg_empty (&( "position" )) 10).
  rewrite (Int64Array.undef_seg_empty (&( "prefix_low" )) 10).
  rewrite (Int64Array.undef_seg_empty (&( "prefix_high" )) 10).
  sep_apply_l_atomic (Int64Array.seg_to_full (&( "position" )) 0 10 pp).
  sep_apply_l_atomic (Int64Array.seg_to_full (&( "prefix_low" )) 0 10 pl).
  sep_apply_l_atomic (Int64Array.seg_to_full (&( "prefix_high" )) 0 10 ph).
  repeat rewrite Z.mul_0_l.
  repeat rewrite Z.add_0_r.
  repeat rewrite Z.sub_0_r.
  split_pure_spatial.
  -
    cancel (Int64Array.full width k ws).
    cancel (IntArray.full dimension n ds).
    cancel (IntArray.full movement n ms).
    cancel (Int64Array.full (&( "delta" )) 10 dd).
    cancel (Int64Array.full (&( "low" )) 10 ll).
    cancel (Int64Array.full (&( "high" )) 10 hh).
    cancel (Int64Array.full (&( "factorial_inverse" )) (k + 2) fi).
    cancel (Int64Array.undef_seg (&( "factorial_inverse" )) (k + 2) 13).
    cancel (Int64Array.full (&( "position" )) 10 pp).
    cancel (Int64Array.full (&( "prefix_low" )) 10 pl).
    cancel (Int64Array.full (&( "prefix_high" )) 10 ph).
  - repeat lazymatch goal with | |- _ |-- (_ && _) => apply _derivable1_andp_intros end; dump_pre_spatial; try assumption; try reflexivity; try lia.
    apply walk_zero_extrema__total_array_initialization. exact PreH31.
Qed.

Lemma proof_of_total_steps_entail_wit_13_split_goal_1 : total_steps_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try reflexivity.
  all: try assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_13_split_goal_2 : total_steps_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try reflexivity.
  all: try assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_13 : total_steps_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_13_split_goal_2.
Qed.

Lemma proof_of_total_steps_entail_wit_14_split_goal_1 : total_steps_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_14_split_goal_2 : total_steps_entail_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_14 : total_steps_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_14_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_14_split_goal_2.
Qed.

Lemma proof_of_total_steps_entail_wit_15 : total_steps_entail_wit_15.
Proof.
  LLM_pre_process ltac:(assumption || reflexivity).
  assert (Hz : z = 10) by lia.
  rewrite Hz in *.
  Exists dd ll hh fi pp pl ph cs bs.
  split_pure_spatial.
  2: {
    repeat lazymatch goal with | |- _ |-- (_ && _) => apply _derivable1_andp_intros end; dump_pre_spatial; try assumption; try lia.
    all: try solve [rewrite PreH36; reflexivity].
    all: try solve [unfold WalkFactors; intros axis Ha; lia].
    rewrite PreH37, PreH38.
    apply horizon_zero__total_array_initialization. lia.
  }
  rewrite !Int64Array.undef_seg_empty.
  sep_apply_l_atomic (Int64Array.seg_to_full (&( "constant" )) 0 10 cs).
  sep_apply_l_atomic (Int64Array.seg_to_full (&( "decrease" )) 0 10 bs).
  rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r.
  cancel (Int64Array.full width k ws).
  cancel (IntArray.full dimension n ds).
  cancel (IntArray.full movement n ms).
  cancel (Int64Array.full (&( "delta" )) 10 dd).
  cancel (Int64Array.full (&( "low" )) 10 ll).
  cancel (Int64Array.full (&( "high" )) 10 hh).
  cancel (Int64Array.full (&( "factorial_inverse" )) (k + 2) fi).
  cancel (Int64Array.undef_seg (&( "factorial_inverse" )) (k + 2) 13).
  cancel (Int64Array.full (&( "position" )) 10 pp).
  cancel (Int64Array.full (&( "prefix_low" )) 10 pl).
  cancel (Int64Array.full (&( "prefix_high" )) 10 ph).
  cancel (Int64Array.full (&( "constant" )) 10 cs).
  cancel (Int64Array.full (&( "decrease" )) 10 bs).
Qed.

Lemma proof_of_total_steps_entail_wit_16_1_split_goal_1 : total_steps_entail_wit_16_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same in PreH1 by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_1_split_goal_2 : total_steps_entail_wit_16_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 j ltac:(lia)) as Hw.
  eapply walk_factor_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_1_split_goal_3 : total_steps_entail_wit_16_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_survival_extrema_extend__factor_negative_zero_extra
    ws ds ms n r j pp pl ph ltac:(lia) PreH35) as Ecount.
  rewrite Z.max_l in Ecount by lia.
  rewrite Ecount, Z.mul_0_r. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_16_1_split_goal_4 : total_steps_entail_wit_16_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_1_split_goal_5 : total_steps_entail_wit_16_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_1 : total_steps_entail_wit_16_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_1_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_1_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_1_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_1_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_1_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_1 : total_steps_entail_wit_16_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same in PreH1 by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_2 : total_steps_entail_wit_16_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 j ltac:(lia)) as Hw.
  eapply walk_factor_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_3 : total_steps_entail_wit_16_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_survival_extrema_extend__factor_negative_zero_extra
    ws ds ms n r j pp pl ph ltac:(lia) PreH35) as Ecount.
  rewrite Z.max_r in Ecount by lia.
  rewrite PreH48, Ecount.
  apply Z.mul_rem_idemp_l. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_4 : total_steps_entail_wit_16_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos
    (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))
    1000000007 ltac:(nia) ltac:(lia)) as Hrem. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_5 : total_steps_entail_wit_16_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos
    (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))
    1000000007 ltac:(nia) ltac:(lia)) as Hrem. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_6 : total_steps_entail_wit_16_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2_split_goal_7 : total_steps_entail_wit_16_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_2 : total_steps_entail_wit_16_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_2_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_3_split_goal_1 : total_steps_entail_wit_16_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_3_split_goal_2 : total_steps_entail_wit_16_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_negative_factors__factor_negative_extra; try eassumption; try lia.
  - match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => exact (H j ltac:(lia)) end.
  - intros s Hs. match goal with H : forall a : Z, 0<=a /\ a<n -> _ |- _ => exact (proj2 (H s Hs)) end.
Qed.

Lemma proof_of_total_steps_entail_wit_16_3_split_goal_3 : total_steps_entail_wit_16_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_negative_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_3_split_goal_4 : total_steps_entail_wit_16_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_3_split_goal_5 : total_steps_entail_wit_16_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_3 : total_steps_entail_wit_16_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_3_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_3_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_3_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_3_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_3_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_1 : total_steps_entail_wit_16_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_2 : total_steps_entail_wit_16_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_negative_factors__factor_negative_extra; try eassumption; try lia.
  - match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => exact (H j ltac:(lia)) end.
  - intros s Hs. match goal with H : forall a : Z, 0<=a /\ a<n -> _ |- _ => exact (proj2 (H s Hs)) end.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_3 : total_steps_entail_wit_16_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_update__factor_negative_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_4 : total_steps_entail_wit_16_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle * (Znth j ws 0 - (Znth j ph 0 - Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_5 : total_steps_entail_wit_16_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle * (Znth j ws 0 - (Znth j ph 0 - Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_6 : total_steps_entail_wit_16_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4_split_goal_7 : total_steps_entail_wit_16_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_4 : total_steps_entail_wit_16_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_4_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_5_split_goal_1 : total_steps_entail_wit_16_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_5_split_goal_2 : total_steps_entail_wit_16_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
  intros t Ht.
  pose proof (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia) ltac:(lia) t Ht) as E.
  rewrite Z.sub_0_r. exact E.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_5_split_goal_3 : total_steps_entail_wit_16_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_5_split_goal_4 : total_steps_entail_wit_16_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_5_split_goal_5 : total_steps_entail_wit_16_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_5 : total_steps_entail_wit_16_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_5_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_5_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_5_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_5_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_5_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_1 : total_steps_entail_wit_16_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_2 : total_steps_entail_wit_16_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
  intros t Ht.
  pose proof (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia) ltac:(lia) t Ht) as E.
  rewrite Z.sub_0_r. exact E.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_3 : total_steps_entail_wit_16_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_mul__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_4 : total_steps_entail_wit_16_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_5 : total_steps_entail_wit_16_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_6 : total_steps_entail_wit_16_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6_split_goal_7 : total_steps_entail_wit_16_6_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_6 : total_steps_entail_wit_16_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_6_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_7_split_goal_1 : total_steps_entail_wit_16_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_7_split_goal_2 : total_steps_entail_wit_16_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_positive_extra_factors__factor_positive_extra; try eassumption; try lia.
  - apply PreH15; lia.
  - intros s Hs. exact (proj2 (PreH16 s Hs)).
Qed.

Lemma proof_of_total_steps_entail_wit_16_7_split_goal_3 : total_steps_entail_wit_16_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_7_split_goal_4 : total_steps_entail_wit_16_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_7_split_goal_5 : total_steps_entail_wit_16_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_7 : total_steps_entail_wit_16_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_7_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_7_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_7_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_7_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_7_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_1 : total_steps_entail_wit_16_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_2 : total_steps_entail_wit_16_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_positive_extra_factors__factor_positive_extra; try eassumption; try lia.
  - apply PreH15; lia.
  - intros s Hs. exact (proj2 (PreH16 s Hs)).
Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_3 : total_steps_entail_wit_16_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_mul__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_4 : total_steps_entail_wit_16_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by nia.
  all: pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)) as Hmod; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_5 : total_steps_entail_wit_16_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by nia.
  all: pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)) as Hmod; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_6 : total_steps_entail_wit_16_8_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_8_split_goal_7 : total_steps_entail_wit_16_8_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_8 : total_steps_entail_wit_16_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_8_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_9_split_goal_1 : total_steps_entail_wit_16_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_9_split_goal_2 : total_steps_entail_wit_16_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_zero_factor_extend__factor_zero_drift ws ds ms n r j cs bs dd ll hh pp pl ph);
    try eassumption; try (apply PreH14; lia); lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_9_split_goal_3 : total_steps_entail_wit_16_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_prefix_dead_residue__factor_zero_drift ws ds ms n r pp pl ph j);
    try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_9_split_goal_4 : total_steps_entail_wit_16_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_9_split_goal_5 : total_steps_entail_wit_16_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_9 : total_steps_entail_wit_16_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_9_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_9_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_9_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_9_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_9_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_1 : total_steps_entail_wit_16_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_05_08; try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_2 : total_steps_entail_wit_16_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_zero_factor_extend__factor_zero_drift ws ds ms n r j cs bs dd ll hh pp pl ph);
    try eassumption; try (apply PreH14; lia); lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_3 : total_steps_entail_wit_16_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_prefix_live_residue__factor_zero_drift ws ds ms n r pp pl ph j first_cycle);
    try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_4 : total_steps_entail_wit_16_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)).
  lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_5 : total_steps_entail_wit_16_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)).
  lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_6 : total_steps_entail_wit_16_10_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10_split_goal_7 : total_steps_entail_wit_16_10_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_10 : total_steps_entail_wit_16_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_10_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_11_split_goal_1 : total_steps_entail_wit_16_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_11_split_goal_2 : total_steps_entail_wit_16_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 j ltac:(lia)) as Hw.
  eapply walk_factor_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_11_split_goal_3 : total_steps_entail_wit_16_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_survival_extrema_extend__factor_negative_zero_extra
    ws ds ms n r j pp pl ph ltac:(lia) PreH36) as Ecount.
  rewrite Z.max_l in Ecount by lia.
  rewrite Ecount, Z.mul_0_r. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_16_11_split_goal_4 : total_steps_entail_wit_16_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_11_split_goal_5 : total_steps_entail_wit_16_11_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_11 : total_steps_entail_wit_16_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_11_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_11_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_11_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_11_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_11_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_1 : total_steps_entail_wit_16_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_2 : total_steps_entail_wit_16_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 j ltac:(lia)) as Hw.
  eapply walk_factor_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_3 : total_steps_entail_wit_16_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_survival_extrema_extend__factor_negative_zero_extra
    ws ds ms n r j pp pl ph ltac:(lia) PreH36) as Ecount.
  rewrite Z.max_r in Ecount by lia.
  rewrite PreH49, Ecount.
  apply Z.mul_rem_idemp_l. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_4 : total_steps_entail_wit_16_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos
    (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))
    1000000007 ltac:(nia) ltac:(lia)) as Hrem. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_5 : total_steps_entail_wit_16_12_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos
    (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))
    1000000007 ltac:(nia) ltac:(lia)) as Hrem. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_6 : total_steps_entail_wit_16_12_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12_split_goal_7 : total_steps_entail_wit_16_12_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_12 : total_steps_entail_wit_16_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_12_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_13_split_goal_1 : total_steps_entail_wit_16_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_13_split_goal_2 : total_steps_entail_wit_16_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_negative_factors__factor_negative_extra; try eassumption; try lia.
  - match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => exact (H j ltac:(lia)) end.
  - intros s Hs. match goal with H : forall a : Z, 0<=a /\ a<n -> _ |- _ => exact (proj2 (H s Hs)) end.
Qed.

Lemma proof_of_total_steps_entail_wit_16_13_split_goal_3 : total_steps_entail_wit_16_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_negative_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_13_split_goal_4 : total_steps_entail_wit_16_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_13_split_goal_5 : total_steps_entail_wit_16_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_13 : total_steps_entail_wit_16_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_13_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_13_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_13_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_13_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_13_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_1 : total_steps_entail_wit_16_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_2 : total_steps_entail_wit_16_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_negative_factors__factor_negative_extra; try eassumption; try lia.
  - match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => exact (H j ltac:(lia)) end.
  - intros s Hs. match goal with H : forall a : Z, 0<=a /\ a<n -> _ |- _ => exact (proj2 (H s Hs)) end.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_3 : total_steps_entail_wit_16_14_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_update__factor_negative_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_4 : total_steps_entail_wit_16_14_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle * (Znth j ws 0 - (Znth j ph 0 - Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_5 : total_steps_entail_wit_16_14_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle * (Znth j ws 0 - (Znth j ph 0 - Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_6 : total_steps_entail_wit_16_14_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14_split_goal_7 : total_steps_entail_wit_16_14_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_14 : total_steps_entail_wit_16_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_14_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_15_split_goal_1 : total_steps_entail_wit_16_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_25_28; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_15_split_goal_2 : total_steps_entail_wit_16_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
  intros t Ht.
  pose proof (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia) ltac:(lia) t Ht) as E.
  rewrite Z.sub_0_r. exact E.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_15_split_goal_3 : total_steps_entail_wit_16_15_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_15_split_goal_4 : total_steps_entail_wit_16_15_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_15_split_goal_5 : total_steps_entail_wit_16_15_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_15 : total_steps_entail_wit_16_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_15_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_15_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_15_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_15_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_15_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_1 : total_steps_entail_wit_16_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_25_28; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_2 : total_steps_entail_wit_16_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
  intros t Ht.
  pose proof (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia) ltac:(lia) t Ht) as E.
  rewrite Z.sub_0_r. exact E.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_3 : total_steps_entail_wit_16_16_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_mul__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_4 : total_steps_entail_wit_16_16_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_5 : total_steps_entail_wit_16_16_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_6 : total_steps_entail_wit_16_16_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16_split_goal_7 : total_steps_entail_wit_16_16_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_16 : total_steps_entail_wit_16_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_16_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_17_split_goal_1 : total_steps_entail_wit_16_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_21_24; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_17_split_goal_2 : total_steps_entail_wit_16_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_positive_extra_factors__factor_positive_extra; try eassumption; try lia.
  - apply PreH16; lia.
  - intros s Hs. exact (proj2 (PreH17 s Hs)).
Qed.

Lemma proof_of_total_steps_entail_wit_16_17_split_goal_3 : total_steps_entail_wit_16_17_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_17_split_goal_4 : total_steps_entail_wit_16_17_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_17_split_goal_5 : total_steps_entail_wit_16_17_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_17 : total_steps_entail_wit_16_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_17_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_17_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_17_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_17_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_17_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_1 : total_steps_entail_wit_16_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_horizon_prefix_extend__factor_transition_21_24; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_2 : total_steps_entail_wit_16_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_positive_extra_factors__factor_positive_extra; try eassumption; try lia.
  - apply PreH16; lia.
  - intros s Hs. exact (proj2 (PreH17 s Hs)).
Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_3 : total_steps_entail_wit_16_18_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_mul__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_4 : total_steps_entail_wit_16_18_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by nia.
  all: pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)) as Hmod; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_5 : total_steps_entail_wit_16_18_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by nia.
  all: pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)) as Hmod; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_6 : total_steps_entail_wit_16_18_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_18_split_goal_7 : total_steps_entail_wit_16_18_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_18 : total_steps_entail_wit_16_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_18_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_19_split_goal_1 : total_steps_entail_wit_16_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_19_split_goal_2 : total_steps_entail_wit_16_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_19_split_goal_3 : total_steps_entail_wit_16_19_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_19_split_goal_4 : total_steps_entail_wit_16_19_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_19_split_goal_5 : total_steps_entail_wit_16_19_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_19 : total_steps_entail_wit_16_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_19_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_19_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_19_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_19_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_19_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_1 : total_steps_entail_wit_16_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_2 : total_steps_entail_wit_16_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_3 : total_steps_entail_wit_16_20_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_4 : total_steps_entail_wit_16_20_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_5 : total_steps_entail_wit_16_20_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_6 : total_steps_entail_wit_16_20_split_goal_6.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20_split_goal_7 : total_steps_entail_wit_16_20_split_goal_7.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_20 : total_steps_entail_wit_16_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_20_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_21_split_goal_1 : total_steps_entail_wit_16_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  pose proof (PreH16 j ltac:(lia)) as Hw.
  pose proof (PreH21 j ltac:(lia)) as [Ed [Hl [Hh Hrest]]].
  eapply walk_negative_zero_horizon_keep__factor_negative_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_21_split_goal_2 : total_steps_entail_wit_16_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 j ltac:(lia)) as Hw.
  eapply walk_factor_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_21_split_goal_3 : total_steps_entail_wit_16_21_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_survival_extrema_extend__factor_negative_zero_extra
    ws ds ms n r j pp pl ph ltac:(lia) PreH36) as Ecount.
  rewrite Z.max_l in Ecount by lia.
  rewrite Ecount, Z.mul_0_r. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_16_21_split_goal_4 : total_steps_entail_wit_16_21_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_21_split_goal_5 : total_steps_entail_wit_16_21_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_21 : total_steps_entail_wit_16_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_21_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_21_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_21_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_21_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_21_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_1 : total_steps_entail_wit_16_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  pose proof (PreH16 j ltac:(lia)) as Hw.
  pose proof (PreH21 j ltac:(lia)) as [Ed [Hl [Hh Hrest]]].
  eapply walk_negative_zero_horizon_keep__factor_negative_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_2 : total_steps_entail_wit_16_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 j ltac:(lia)) as Hw.
  eapply walk_factor_prefix_extend__factor_transition_21_24; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_3 : total_steps_entail_wit_16_22_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_survival_extrema_extend__factor_negative_zero_extra
    ws ds ms n r j pp pl ph ltac:(lia) PreH36) as Ecount.
  rewrite Z.max_r in Ecount by lia.
  rewrite PreH49, Ecount.
  apply Z.mul_rem_idemp_l. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_4 : total_steps_entail_wit_16_22_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos
    (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))
    1000000007 ltac:(nia) ltac:(lia)) as Hrem. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_5 : total_steps_entail_wit_16_22_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos
    (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))
    1000000007 ltac:(nia) ltac:(lia)) as Hrem. lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_6 : total_steps_entail_wit_16_22_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22_split_goal_7 : total_steps_entail_wit_16_22_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth by lia. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_22 : total_steps_entail_wit_16_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_22_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_23_split_goal_1 : total_steps_entail_wit_16_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_negative_extra_horizon_keep__factor_negative_extra; try eassumption; try lia.
  match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => pose proof (H j ltac:(lia)) end.
  match goal with H : WalkExtrema ds ms n n 10 dd ll hh |- _ => pose proof (H j ltac:(lia)) as [Ed [Hl [Hh Rest]]] end.
  match goal with H : WalkExtrema ds ms n r 10 pp pl ph |- _ => pose proof (H j ltac:(lia)) as [Ep [Hpl [Hph Restp]]] end.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_23_split_goal_2 : total_steps_entail_wit_16_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_negative_factors__factor_negative_extra; try eassumption; try lia.
  - match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => exact (H j ltac:(lia)) end.
  - intros s Hs. match goal with H : forall a : Z, 0<=a /\ a<n -> _ |- _ => exact (proj2 (H s Hs)) end.
Qed.

Lemma proof_of_total_steps_entail_wit_16_23_split_goal_3 : total_steps_entail_wit_16_23_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_negative_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_23_split_goal_4 : total_steps_entail_wit_16_23_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_23_split_goal_5 : total_steps_entail_wit_16_23_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_23 : total_steps_entail_wit_16_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_23_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_23_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_23_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_23_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_23_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_1 : total_steps_entail_wit_16_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_negative_extra_horizon_keep__factor_negative_extra; try eassumption; try lia.
  match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => pose proof (H j ltac:(lia)) end.
  match goal with H : WalkExtrema ds ms n n 10 dd ll hh |- _ => pose proof (H j ltac:(lia)) as [Ed [Hl [Hh Rest]]] end.
  match goal with H : WalkExtrema ds ms n r 10 pp pl ph |- _ => pose proof (H j ltac:(lia)) as [Ep [Hpl [Hph Restp]]] end.
  lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_2 : total_steps_entail_wit_16_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_negative_factors__factor_negative_extra; try eassumption; try lia.
  - match goal with H : forall a : Z, 0<=a /\ a<k -> _ |- _ => exact (H j ltac:(lia)) end.
  - intros s Hs. match goal with H : forall a : Z, 0<=a /\ a<n -> _ |- _ => exact (proj2 (H s Hs)) end.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_3 : total_steps_entail_wit_16_24_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_update__factor_negative_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_4 : total_steps_entail_wit_16_24_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle * (Znth j ws 0 - (Znth j ph 0 - Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_5 : total_steps_entail_wit_16_24_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle * (Znth j ws 0 - (Znth j ph 0 - Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_6 : total_steps_entail_wit_16_24_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24_split_goal_7 : total_steps_entail_wit_16_24_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_24 : total_steps_entail_wit_16_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_24_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_25_split_goal_1 : total_steps_entail_wit_16_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_positive_zero_horizon_keep__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_25_split_goal_2 : total_steps_entail_wit_16_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
  intros t Ht.
  pose proof (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia) ltac:(lia) t Ht) as E.
  rewrite Z.sub_0_r. exact E.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_25_split_goal_3 : total_steps_entail_wit_16_25_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_25_split_goal_4 : total_steps_entail_wit_16_25_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_25_split_goal_5 : total_steps_entail_wit_16_25_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_25 : total_steps_entail_wit_16_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_25_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_25_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_25_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_25_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_25_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_1 : total_steps_entail_wit_16_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  rewrite Z.quot_div_nonneg in * by lia.
  eapply walk_positive_zero_horizon_keep__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_2 : total_steps_entail_wit_16_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (walk_axis_bounds__factor_positive_zero_extra ws ds ms n k dd ll hh j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia)) as [HC HB].
  eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
  intros t Ht.
  pose proof (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(lia) ltac:(lia) t Ht) as E.
  rewrite Z.sub_0_r. exact E.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_3 : total_steps_entail_wit_16_26_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_mul__factor_positive_zero_extra; eassumption || lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_4 : total_steps_entail_wit_16_26_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_5 : total_steps_entail_wit_16_26_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)); lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_6 : total_steps_entail_wit_16_26_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26_split_goal_7 : total_steps_entail_wit_16_26_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_26 : total_steps_entail_wit_16_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_26_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_27_split_goal_1 : total_steps_entail_wit_16_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  pose proof (PreH16 j ltac:(lia)) as Hw.
  pose proof (PreH21 j ltac:(lia)) as [Ed [Hl [Hh Hrest]]].
  eapply walk_positive_extra_horizon_keep__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_27_split_goal_2 : total_steps_entail_wit_16_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_positive_extra_factors__factor_positive_extra; try eassumption; try lia.
  - apply PreH16; lia.
  - intros s Hs. exact (proj2 (PreH17 s Hs)).
Qed.

Lemma proof_of_total_steps_entail_wit_16_27_split_goal_3 : total_steps_entail_wit_16_27_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_zero__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_27_split_goal_4 : total_steps_entail_wit_16_27_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_27_split_goal_5 : total_steps_entail_wit_16_27_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_27 : total_steps_entail_wit_16_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_27_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_27_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_27_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_27_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_27_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_1 : total_steps_entail_wit_16_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Znth_replace_Znth_Same in * by lia.
  rewrite Z.quot_div_nonneg in * by lia.
  pose proof (PreH16 j ltac:(lia)) as Hw.
  pose proof (PreH21 j ltac:(lia)) as [Ed [Hl [Hh Hrest]]].
  eapply walk_positive_extra_horizon_keep__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_2 : total_steps_entail_wit_16_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_positive_extra_factors__factor_positive_extra; try eassumption; try lia.
  - apply PreH16; lia.
  - intros s Hs. exact (proj2 (PreH17 s Hs)).
Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_3 : total_steps_entail_wit_16_28_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply walk_first_cycle_mul__factor_positive_extra; eassumption || lia.

Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_4 : total_steps_entail_wit_16_28_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by nia.
  all: pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)) as Hmod; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_5 : total_steps_entail_wit_16_28_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by nia.
  all: pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)) as Hmod; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_6 : total_steps_entail_wit_16_28_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_28_split_goal_7 : total_steps_entail_wit_16_28_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.

Qed.

Lemma proof_of_total_steps_entail_wit_16_28 : total_steps_entail_wit_16_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_28_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_29_split_goal_1 : total_steps_entail_wit_16_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_29_split_goal_2 : total_steps_entail_wit_16_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_29_split_goal_3 : total_steps_entail_wit_16_29_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_29_split_goal_4 : total_steps_entail_wit_16_29_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_29_split_goal_5 : total_steps_entail_wit_16_29_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_29 : total_steps_entail_wit_16_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_29_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_29_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_29_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_29_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_29_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_1 : total_steps_entail_wit_16_30_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_2 : total_steps_entail_wit_16_30_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_3 : total_steps_entail_wit_16_30_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_4 : total_steps_entail_wit_16_30_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_5 : total_steps_entail_wit_16_30_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_6 : total_steps_entail_wit_16_30_split_goal_6.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30_split_goal_7 : total_steps_entail_wit_16_30_split_goal_7.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH3 PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_30 : total_steps_entail_wit_16_30.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_30_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_31_split_goal_1 : total_steps_entail_wit_16_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_31_split_goal_2 : total_steps_entail_wit_16_31_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_31_split_goal_3 : total_steps_entail_wit_16_31_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_31_split_goal_4 : total_steps_entail_wit_16_31_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_31_split_goal_5 : total_steps_entail_wit_16_31_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_31 : total_steps_entail_wit_16_31.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_31_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_31_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_31_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_31_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_31_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_1 : total_steps_entail_wit_16_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_2 : total_steps_entail_wit_16_32_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_3 : total_steps_entail_wit_16_32_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_4 : total_steps_entail_wit_16_32_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_5 : total_steps_entail_wit_16_32_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_6 : total_steps_entail_wit_16_32_split_goal_6.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32_split_goal_7 : total_steps_entail_wit_16_32_split_goal_7.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_32 : total_steps_entail_wit_16_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_32_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_33_split_goal_1 : total_steps_entail_wit_16_33_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_33_split_goal_2 : total_steps_entail_wit_16_33_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_33_split_goal_3 : total_steps_entail_wit_16_33_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_33_split_goal_4 : total_steps_entail_wit_16_33_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_33_split_goal_5 : total_steps_entail_wit_16_33_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_33 : total_steps_entail_wit_16_33.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_33_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_33_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_33_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_33_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_33_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_1 : total_steps_entail_wit_16_34_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_2 : total_steps_entail_wit_16_34_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_3 : total_steps_entail_wit_16_34_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_4 : total_steps_entail_wit_16_34_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_5 : total_steps_entail_wit_16_34_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_6 : total_steps_entail_wit_16_34_split_goal_6.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34_split_goal_7 : total_steps_entail_wit_16_34_split_goal_7.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH4 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_34 : total_steps_entail_wit_16_34.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_34_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_35_split_goal_1 : total_steps_entail_wit_16_35_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_35_split_goal_2 : total_steps_entail_wit_16_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_35_split_goal_3 : total_steps_entail_wit_16_35_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_35_split_goal_4 : total_steps_entail_wit_16_35_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_35_split_goal_5 : total_steps_entail_wit_16_35_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_35 : total_steps_entail_wit_16_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_35_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_35_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_35_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_35_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_35_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_1 : total_steps_entail_wit_16_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_2 : total_steps_entail_wit_16_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_3 : total_steps_entail_wit_16_36_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_4 : total_steps_entail_wit_16_36_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_5 : total_steps_entail_wit_16_36_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_6 : total_steps_entail_wit_16_36_split_goal_6.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36_split_goal_7 : total_steps_entail_wit_16_36_split_goal_7.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_36 : total_steps_entail_wit_16_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_36_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_37_split_goal_1 : total_steps_entail_wit_16_37_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_37_split_goal_2 : total_steps_entail_wit_16_37_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_37_split_goal_3 : total_steps_entail_wit_16_37_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_37_split_goal_4 : total_steps_entail_wit_16_37_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_37_split_goal_5 : total_steps_entail_wit_16_37_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_37 : total_steps_entail_wit_16_37.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_37_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_37_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_37_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_37_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_37_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_1 : total_steps_entail_wit_16_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_2 : total_steps_entail_wit_16_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_3 : total_steps_entail_wit_16_38_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_4 : total_steps_entail_wit_16_38_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_5 : total_steps_entail_wit_16_38_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_6 : total_steps_entail_wit_16_38_split_goal_6.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38_split_goal_7 : total_steps_entail_wit_16_38_split_goal_7.
Proof.
  LLM_pre_process ltac:(assumption).
  all: exfalso; clear - PreH5 PreH7 PreH11 PreH42 PreH45 PreH51;
    rewrite Znth_replace_Znth_Same in PreH51 by lia; lia.
Qed.

Lemma proof_of_total_steps_entail_wit_16_38 : total_steps_entail_wit_16_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_38_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_16_39_split_goal_1 : total_steps_entail_wit_16_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same in * by lia.
  eapply walk_zero_horizon_extend__factor_zero_drift; try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_39_split_goal_2 : total_steps_entail_wit_16_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_zero_factor_extend__factor_zero_drift ws ds ms n r j cs bs dd ll hh pp pl ph);
    try eassumption; try (apply PreH14; lia); lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_39_split_goal_3 : total_steps_entail_wit_16_39_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_prefix_dead_residue__factor_zero_drift ws ds ms n r pp pl ph j);
    try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_39_split_goal_4 : total_steps_entail_wit_16_39_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_39_split_goal_5 : total_steps_entail_wit_16_39_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_39 : total_steps_entail_wit_16_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_39_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_39_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_39_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_39_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_39_split_goal_5.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_1 : total_steps_entail_wit_16_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same in * by lia.
  eapply walk_zero_horizon_extend__factor_zero_drift; try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_2 : total_steps_entail_wit_16_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_zero_factor_extend__factor_zero_drift ws ds ms n r j cs bs dd ll hh pp pl ph);
    try eassumption; try (apply PreH14; lia); lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_3 : total_steps_entail_wit_16_40_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (walk_prefix_live_residue__factor_zero_drift ws ds ms n r pp pl ph j first_cycle);
    try eassumption; lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_4 : total_steps_entail_wit_16_40_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)).
  lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_5 : total_steps_entail_wit_16_40_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (first_cycle*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 ltac:(lia)).
  lia.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_6 : total_steps_entail_wit_16_40_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40_split_goal_7 : total_steps_entail_wit_16_40_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
  Unshelve. all: assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_16_40 : total_steps_entail_wit_16_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_6.
  - Goal_apply proof_of_total_steps_entail_wit_16_40_split_goal_7.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1_split_goal_1 : total_steps_entail_wit_17_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j=k) by lia; subst j. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1_split_goal_2 : total_steps_entail_wit_17_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j=k) by lia; subst j.
  assert (HB : stationary=0 \/ survivors=0) by lia.
  assert (Hnn : 0<n) by lia.
  assert (Hrr : 0<=r) by lia.
  assert (Hkk : 1<=k<=10) by lia.
  pose proof (walk_residue_affine__residue_accumulation ws ds ms n r k dd ll hh cs bs stationary survivors valid last
    Hnn Hrr ltac:(assumption) Hkk ltac:(assumption) ltac:(assumption) ltac:(assumption) HB ltac:(assumption) ltac:(assumption)) as EA.
  pose proof (walk_residue_step__residue_accumulation ws ds ms n r Hrr) as ES.
  match goal with HL : Zlength ws=k |- _ => rewrite HL in ES end.
  pose proof (walk_residue_nonnegative__residue_accumulation ws ds ms n r) as HR.
  pose proof (walk_count_nonnegative__residue_accumulation ws ds ms n r k) as HC.  assert (EV : valid=1).
  { match goal with HH : WalkHorizon cs bs k survivors valid last |- _ =>
      destruct HH as [_ [[HV|HV] _]]; [contradiction|exact HV] end. }
  destruct (Z.eq_dec valid 1) as [E|E]; [|contradiction].
  pose proof (walk_affine_nonnegative__residue_accumulation ws ds ms n r k cs bs survivors valid last
    ltac:(assumption) ltac:(assumption) EV) as HA.
  assert (EN : walk_residue_sum ws ds ms n (r+1) =
    walk_residue_sum ws ds ms n r + walk_survival_count ws ds ms n r k + affine_sum cs bs k last) by lia.
  rewrite EN.
  match goal with H : answer=_ |- _ => rewrite H end.
  match goal with H : first_cycle=_ |- _ => rewrite H end.
  match goal with H : retval=_ |- _ => rewrite H end.
  unfold mod_normalize. apply walk_mod_add_three__residue_accumulation; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1_split_goal_3 : total_steps_entail_wit_17_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.rem_bound_pos (answer+first_cycle) 1000000007 ltac:(lia) ltac:(lia)) as HR.
  all: repeat match goal with |- context [Z.rem ?x 1000000007] => let H := fresh in pose proof (Z.rem_bound_pos x 1000000007 ltac:(lia) ltac:(lia)) as H; lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1_split_goal_4 : total_steps_entail_wit_17_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.rem_bound_pos (answer+first_cycle) 1000000007 ltac:(lia) ltac:(lia)) as HR.
  all: repeat match goal with |- context [Z.rem ?x 1000000007] => let H := fresh in pose proof (Z.rem_bound_pos x 1000000007 ltac:(lia) ltac:(lia)) as H; lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1_split_goal_5 : total_steps_entail_wit_17_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: match goal with H : forall a : Z, 0 <= a < ?bound -> _ |- context [Znth ?idx ?values 0] => specialize (H idx ltac:(lia)); lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1_split_goal_6 : total_steps_entail_wit_17_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: match goal with H : forall a : Z, 0 <= a < ?bound -> _ |- context [Znth ?idx ?values 0] => specialize (H idx ltac:(lia)); lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_1 : total_steps_entail_wit_17_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_17_1_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_17_1_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_17_1_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_17_1_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_17_1_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_17_1_split_goal_6.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2_split_goal_1 : total_steps_entail_wit_17_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j=k) by lia; subst j. subst valid. assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2_split_goal_2 : total_steps_entail_wit_17_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j=k) by lia; subst j.
  assert (HB : stationary=0 \/ survivors=0) by lia.
  assert (Hnn : 0<n) by lia.
  assert (Hrr : 0<=r) by lia.
  assert (Hkk : 1<=k<=10) by lia.
  pose proof (walk_residue_affine__residue_accumulation ws ds ms n r k dd ll hh cs bs stationary survivors valid last
    Hnn Hrr ltac:(assumption) Hkk ltac:(assumption) ltac:(assumption) ltac:(assumption) HB ltac:(assumption) ltac:(assumption)) as EA.
  pose proof (walk_residue_step__residue_accumulation ws ds ms n r Hrr) as ES.
  match goal with HL : Zlength ws=k |- _ => rewrite HL in ES end.
  pose proof (walk_residue_nonnegative__residue_accumulation ws ds ms n r) as HR.
  pose proof (walk_count_nonnegative__residue_accumulation ws ds ms n r k) as HC.  destruct (Z.eq_dec valid 1) as [E|E]; [lia|].
  assert (EN : walk_residue_sum ws ds ms n (r+1) =
    walk_residue_sum ws ds ms n r + walk_survival_count ws ds ms n r k) by lia.
  rewrite EN.
  match goal with H : answer=_ |- _ => rewrite H end.
  match goal with H : first_cycle=_ |- _ => rewrite H end.
  apply walk_mod_add__residue_accumulation; assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2_split_goal_3 : total_steps_entail_wit_17_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.rem_bound_pos (answer+first_cycle) 1000000007 ltac:(lia) ltac:(lia)) as HR.
  all: repeat match goal with |- context [Z.rem ?x 1000000007] => let H := fresh in pose proof (Z.rem_bound_pos x 1000000007 ltac:(lia) ltac:(lia)) as H; lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2_split_goal_4 : total_steps_entail_wit_17_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.rem_bound_pos (answer+first_cycle) 1000000007 ltac:(lia) ltac:(lia)) as HR.
  all: repeat match goal with |- context [Z.rem ?x 1000000007] => let H := fresh in pose proof (Z.rem_bound_pos x 1000000007 ltac:(lia) ltac:(lia)) as H; lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2_split_goal_5 : total_steps_entail_wit_17_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: match goal with H : forall a : Z, 0 <= a < ?bound -> _ |- context [Znth ?idx ?values 0] => specialize (H idx ltac:(lia)); lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2_split_goal_6 : total_steps_entail_wit_17_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: match goal with H : forall a : Z, 0 <= a < ?bound -> _ |- context [Znth ?idx ?values 0] => specialize (H idx ltac:(lia)); lia end.
Qed.

Lemma proof_of_total_steps_entail_wit_17_2 : total_steps_entail_wit_17_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_17_2_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_17_2_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_17_2_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_17_2_split_goal_4.
  - Goal_apply proof_of_total_steps_entail_wit_17_2_split_goal_5.
  - Goal_apply proof_of_total_steps_entail_wit_17_2_split_goal_6.
Qed.

Lemma proof_of_total_steps_entail_wit_18_1_split_goal_1 : total_steps_entail_wit_18_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 r ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n r 10 pp pl ph j).
  - lia.
  - lia.
  - exact PreH35.
  - exact HM.
  - exact PreH27.
  - exact PreH30.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_18_1_split_goal_2 : total_steps_entail_wit_18_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_1_split_goal_3 : total_steps_entail_wit_18_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_1_split_goal_4 : total_steps_entail_wit_18_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_1 : total_steps_entail_wit_18_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_18_1_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_18_1_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_18_1_split_goal_3.
  - Goal_apply proof_of_total_steps_entail_wit_18_1_split_goal_4.
Qed.

Lemma proof_of_total_steps_entail_wit_18_2_split_goal_1 : total_steps_entail_wit_18_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 r ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n r 10 pp pl ph j).
  - lia.
  - lia.
  - exact PreH35.
  - exact HM.
  - exact PreH27.
  - exact PreH30.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_18_2_split_goal_2 : total_steps_entail_wit_18_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_2_split_goal_3 : total_steps_entail_wit_18_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_2 : total_steps_entail_wit_18_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_18_2_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_18_2_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_18_2_split_goal_3.
Qed.

Lemma proof_of_total_steps_entail_wit_18_3_split_goal_1 : total_steps_entail_wit_18_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 r ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n r 10 pp pl ph j).
  - lia.
  - lia.
  - exact PreH35.
  - exact HM.
  - exact PreH27.
  - exact PreH30.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_r by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_18_3_split_goal_2 : total_steps_entail_wit_18_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_3_split_goal_3 : total_steps_entail_wit_18_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_3 : total_steps_entail_wit_18_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_18_3_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_18_3_split_goal_2.
  - Goal_apply proof_of_total_steps_entail_wit_18_3_split_goal_3.
Qed.

Lemma proof_of_total_steps_entail_wit_18_4_split_goal_1 : total_steps_entail_wit_18_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  rewrite Znth_replace_Znth_Same in PreH1, PreH2 by lia.
  try rewrite Znth_replace_Znth_Same by lia.
  pose proof (PreH11 r ltac:(lia)) as [_ HM].
  eapply (walk_extrema_update__extrema_updates ds ms n r 10 pp pl ph j).
  - lia.
  - lia.
  - exact PreH35.
  - exact HM.
  - exact PreH27.
  - exact PreH30.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.min_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.min_l by lia. reflexivity.
  - intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
    + repeat rewrite Znth_replace_Znth_Same by lia.
      rewrite Z.max_l by lia. reflexivity.
    + repeat rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH30 a Ha) as [E [_ [_ [B _]]]].
      pose proof (B r ltac:(lia)) as Bt. rewrite <- E in Bt.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_total_steps_entail_wit_18_4_split_goal_2 : total_steps_entail_wit_18_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  Unshelve.
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_total_steps_entail_wit_18_4 : total_steps_entail_wit_18_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_entail_wit_18_4_split_goal_1.
  - Goal_apply proof_of_total_steps_entail_wit_18_4_split_goal_2.
Qed.

Lemma proof_of_total_steps_return_wit_1_split_goal_1 : total_steps_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hr : r = n) by lia.
  subst r.
  assert (Hfinite : stationary = 0 \/ survivors = 0) by lia.
  destruct (walk_finite_exit_sum__periodic_finite_result
    ws ds ms n k dd ll hh stationary survivors
    ltac:(lia) PreH6 ltac:(lia) PreH9 PreH14 PreH19 Hfinite)
    as [exits [Hexits Hsum]].
  pose proof (walk_first_exit_sum_nonnegative__final_results
    ws ds ms n (walk_starts ws) exits Hexits) as Hnonnegative.
  rewrite Hsum in Hnonnegative.
  rewrite Z.rem_mod_nonneg in PreH34 by lia.
  unfold WalkSpec.
  right. exists exits. split.
  - exact Hexits.
  - rewrite Hsum. exact PreH34.
Qed.

Lemma proof_of_total_steps_return_wit_1_split_goal_spatial : total_steps_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_to_undef_full
    &( "factorial_inverse" ) (k + 2) fi).
  sep_apply_l_atomic (Int64Array.undef_full_to_undef_seg
    &( "factorial_inverse" ) (k + 2)).
  sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_full
    &( "factorial_inverse" ) 0 (k + 2) 13 ltac:(lia)).
  replace (&( "factorial_inverse" ) + 0 * sizeof(INT64))
    with (&( "factorial_inverse" )) by lia.
  replace (13 - 0) with 13 by lia.
  cancel (Int64Array.undef_full &( "factorial_inverse" ) 13).
Qed.

Lemma proof_of_total_steps_return_wit_1 : total_steps_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_total_steps_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_total_steps_return_wit_2_split_goal_1 : total_steps_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = k) by lia.
  assert (Es : stationary = 1) by lia.
  assert (Ev : survivors = 1) by lia.
  subst j stationary survivors.
  unfold WalkSpec; left; split; [reflexivity|].
  eapply walk_stationary_survivor__final_results.
  - lia.
  - exact PreH8.
  - lia.
  - exact PreH11.
  - exact PreH16.
  - exact PreH23.
Qed.

Lemma proof_of_total_steps_return_wit_2 : total_steps_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_total_steps_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_total_steps_partial_solve_wit_29_pure_split_goal_1 : total_steps_partial_solve_wit_29_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.rem_bound_pos (factorial*i) 1000000007 ltac:(nia) ltac:(lia)). lia.
Qed.

Lemma proof_of_total_steps_partial_solve_wit_29_pure_split_goal_2 : total_steps_partial_solve_wit_29_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.rem_bound_pos (factorial*i) 1000000007 ltac:(nia) ltac:(lia)). lia.
Qed.

Lemma proof_of_total_steps_partial_solve_wit_29_pure : total_steps_partial_solve_wit_29_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_partial_solve_wit_29_pure_split_goal_1.
  - Goal_apply proof_of_total_steps_partial_solve_wit_29_pure_split_goal_2.
Qed.

Lemma proof_of_total_steps_partial_solve_wit_167_pure_split_goal_1 : total_steps_partial_solve_wit_167_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (try dump_pre_spatial; unfold WalkHorizon in *; tauto).
Qed.

Lemma proof_of_total_steps_partial_solve_wit_167_pure_split_goal_2 : total_steps_partial_solve_wit_167_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: (try dump_pre_spatial; unfold WalkHorizon in *; tauto).
Qed.

Lemma proof_of_total_steps_partial_solve_wit_167_pure_split_goal_3 : total_steps_partial_solve_wit_167_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. assert (j=k) by lia; subst j.
  match goal with H : WalkHorizon cs bs k survivors valid last |- _ => destruct H as [_ [[HV|HV] [HI _]]]; [contradiction|] end.
  assert (HC : survivors=1 /\ forall a, 0 <= a < k -> 0 < Znth a cs 0) by (apply HI; assumption).
  intros a Ha. match goal with HF : WalkFactors ws ds ms n r k cs bs |- _ => destruct (HF a Ha) as [HB [HD _]] end.
  pose proof (proj2 HC a Ha). lia.
Qed.

Lemma proof_of_total_steps_partial_solve_wit_167_pure : total_steps_partial_solve_wit_167_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_total_steps_partial_solve_wit_167_pure_split_goal_1.
  - Goal_apply proof_of_total_steps_partial_solve_wit_167_pure_split_goal_2.
  - Goal_apply proof_of_total_steps_partial_solve_wit_167_pure_split_goal_3.
Qed.
