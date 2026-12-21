From SimpleC.Verification Require Import VCPrelude.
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
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5023 Require Import game_c_program game_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5023 Require Import game_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5023.game_lib.
Local Open Scope sac.

Lemma proof_of_power_mod_entail_wit_1_split_goal_1 : power_mod_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite Z.mul_1_l. rewrite game_rem_mod__power_mod by apply game_power_nonneg__power_mod. apply Z.mod_small. apply game_power_range__power_mod; lia.
Qed.

Lemma proof_of_power_mod_entail_wit_1 : power_mod_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_power_mod_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_1 : power_mod_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite (game_rem_mod__power_mod (answer*base)) by nia. rewrite (game_rem_mod__power_mod (base*base)) by nia. rewrite game_rem_mod__power_mod by (apply Z.mul_nonneg_nonneg; [pose proof (Z.mod_pos_bound (answer*base) 1000000007 ltac:(lia)); lia | apply game_power_nonneg__power_mod]). rewrite game_power_mul_step__power_mod by assumption. rewrite game_rem_mod__power_mod in PreH7 by (apply Z.mul_nonneg_nonneg; [assumption | apply game_power_nonneg__power_mod]). exact PreH7.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_2 : power_mod_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite game_rem_mod__power_mod by nia. pose proof (Z.mod_pos_bound (answer * base) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_3 : power_mod_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite game_rem_mod__power_mod by nia. pose proof (Z.mod_pos_bound (answer * base) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_4 : power_mod_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (game_shift_bounds__power_mod exponent PreH3). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_5 : power_mod_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (game_shift_bounds__power_mod exponent PreH3). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_6 : power_mod_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite game_rem_mod__power_mod by nia. pose proof (Z.mod_pos_bound (base * base) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1_split_goal_7 : power_mod_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite game_rem_mod__power_mod by nia. pose proof (Z.mod_pos_bound (base * base) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_1 : power_mod_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_power_mod_entail_wit_2_1_split_goal_7.
Qed.

Lemma proof_of_power_mod_entail_wit_2_2_split_goal_1 : power_mod_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite (game_rem_mod__power_mod (base*base)) by nia. rewrite game_rem_mod__power_mod by (apply Z.mul_nonneg_nonneg; [assumption | apply game_power_nonneg__power_mod]). rewrite game_power_even_step__power_mod by assumption. rewrite game_rem_mod__power_mod in PreH7 by (apply Z.mul_nonneg_nonneg; [assumption | apply game_power_nonneg__power_mod]). exact PreH7.
Qed.

Lemma proof_of_power_mod_entail_wit_2_2_split_goal_2 : power_mod_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (game_shift_bounds__power_mod exponent PreH3). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_2_split_goal_3 : power_mod_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (game_shift_bounds__power_mod exponent PreH3). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_2_split_goal_4 : power_mod_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite game_rem_mod__power_mod by nia. pose proof (Z.mod_pos_bound (base * base) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_2_split_goal_5 : power_mod_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto). rewrite game_rem_mod__power_mod by nia. pose proof (Z.mod_pos_bound (base * base) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_power_mod_entail_wit_2_2 : power_mod_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_power_mod_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_power_mod_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_power_mod_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_power_mod_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_power_mod_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_power_mod_return_wit_1_split_goal_1 : power_mod_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). subst exponent. unfold game_power in PreH7. rewrite Z.pow_0_r in PreH7. change (Z.rem (answer * 1) 1000000007 = b ^ k mod 1000000007) in PreH7. rewrite Z.mul_1_r, game_rem_mod__power_mod, Z.mod_small in PreH7 by lia. exact PreH7.
Qed.

Lemma proof_of_power_mod_return_wit_1 : power_mod_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_power_mod_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_build_transitions_safety_wit_1_split_goal_1 : build_transitions_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety n ltac:(lia)) as [Hshift Hproduct].
  change (Z.shiftl 1 n <= 2147483647). lia.
Qed.

Lemma proof_of_build_transitions_safety_wit_1_split_goal_2 : build_transitions_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety n ltac:(lia)) as [Hshift Hproduct].
  change (-2147483648 <= Z.shiftl 1 n). lia.
Qed.

Lemma proof_of_build_transitions_safety_wit_1_split_goal_3 : build_transitions_safety_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_build_transitions_safety_wit_1_split_goal_4 : build_transitions_safety_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.



Lemma proof_of_build_transitions_safety_wit_1_split_goal_5 : build_transitions_safety_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_build_transitions_safety_wit_1 : build_transitions_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_transitions_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_build_transitions_safety_wit_1_split_goal_2.
  - Goal_apply proof_of_build_transitions_safety_wit_1_split_goal_3.
  - Goal_apply proof_of_build_transitions_safety_wit_1_split_goal_4.
  - Goal_apply proof_of_build_transitions_safety_wit_1_split_goal_5.
Qed.

Lemma proof_of_build_transitions_entail_wit_1_split_goal_1 : build_transitions_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply game_indexed_shape_table_init__shape_comparison; eauto.
Qed.

Lemma proof_of_build_transitions_entail_wit_1_split_goal_2 : build_transitions_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (small_shift__cf_enter_clear n ltac:(lia)). lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_1_split_goal_3 : build_transitions_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (small_shift__cf_enter_clear n ltac:(lia)). lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_1 : build_transitions_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_transitions_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_build_transitions_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_build_transitions_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_build_transitions_entail_wit_3_split_goal_1 : build_transitions_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (game_zero_degree__bt_reset n equal old de1 em1 ee1 inhabitant
    PreH11 ltac:(lia) ltac:(lia) ltac:(lia)) as Hz.
  lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_3_split_goal_2 : build_transitions_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (game_zero_degree__bt_reset n equal old de1 em1 ee1 inhabitant
    PreH11 ltac:(lia) ltac:(lia) ltac:(lia)) as Hz.
  lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_3_split_goal_3 : build_transitions_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hm : masks = 2 ^ n).
  { rewrite PreH4, Z.shiftl_1_l. reflexivity. }
  exact (game_table_reset_degree__bt_reset n equal old de1 em1 ee1 inhabitant
    PreH11 ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

Lemma proof_of_build_transitions_entail_wit_3 : build_transitions_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_transitions_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_build_transitions_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_build_transitions_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_build_transitions_entail_wit_4_split_goal_1 : build_transitions_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold game_column_order. intros r Hr. lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_4 : build_transitions_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_build_transitions_entail_wit_5_1_split_goal_1 : build_transitions_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite game_bit_shift_div__bt_row_check in PreH3 by lia.
  rewrite game_bit_shift_div__bt_row_check in PreH3 by lia.
  apply game_column_order_extend__bt_row_check; [exact PreH19 | exact PreH3 |].
  intros Heq. lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_5_1 : build_transitions_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_build_transitions_entail_wit_5_2_split_goal_1 : build_transitions_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !game_bit_shift_div__bt_row_check in PreH1, PreH2 by lia.
  apply game_column_order_extend__bt_row_check; [exact PreH18 | exact PreH2 |].
  intros Heq. contradiction.
Qed.

Lemma proof_of_build_transitions_entail_wit_5_2 : build_transitions_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_build_transitions_entail_wit_6_split_goal_1 : build_transitions_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_build_transitions_entail_wit_6_split_goal_2 : build_transitions_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n - 1) with row by lia. exact PreH17.
Qed.

Lemma proof_of_build_transitions_entail_wit_6 : build_transitions_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_transitions_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_build_transitions_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_1 : build_transitions_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ n) by (try rewrite PreH4, Z.shiftl_1_l; reflexivity).
  destruct (game_prefix_defaults__bt_append n equal old column de1 em1 ee1
     inhabitant inhabitant PreH21 ltac:(lia) ltac:(lia) ltac:(lia))
     as (Hd & Hm & He & Hmr & Her).
  rewrite Hd, Hm, He, Hmr, Her.
  assert (Hbits : forall r, n - 1 - new_equal <= r < n - 1 ->
    (old / 2 ^ r) mod 2 = (column / 2 ^ (r + 1)) mod 2).
  { intros r Hr. pose proof (PreH20 r ltac:(lia)) as H.
    rewrite (game_bit__bt_append old r ltac:(lia)),
       (game_bit__bt_append column (r + 1) ltac:(lia)) in H. exact H. }
  assert (Hdiff : new_equal < equal ->
    (old / 2 ^ (n - 2 - new_equal)) mod 2 <>
    (column / 2 ^ (n - 1 - new_equal)) mod 2).
  { intros Hne. lia. }
  pose proof (game_table_prefix_append__bt_append n equal old column new_equal
    de1 em1 ee1 PreH21 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH19 ltac:(lia) Hbits Hdiff) as Hpnew.
  set (d := Znth old (Znth equal de1 nil) 0).
  set (de' := replace_Znth equal (replace_Znth old (d + 1) (Znth equal de1 nil)) de1).
  set (mp := replace_Znth old (replace_Znth d column (Znth old (Znth equal em1 nil) nil)) (Znth equal em1 nil)).
  set (ep := replace_Znth old (replace_Znth d new_equal (Znth old (Znth equal ee1 nil) nil)) (Znth equal ee1 nil)).
  set (em' := replace_Znth equal mp em1).
  set (ee' := replace_Znth equal ep ee1).
  change (game_table_prefix n equal old (column + 1) de' em' ee') in Hpnew.
  pose proof (game_table_prefix_degree_bounds__bt_append n equal old (column + 1)
    de' em' ee' inhabitant Hpnew ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hbnew.
  Exists de' em' ee'.
  split_pure_spatial.
  - assert (Haddr_edge_equal : (( &( "edge_equal" ) ) + equal * (256 * (256 * sizeof(INT)))) =
      IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 equal)
      by (unfold IntArray3.plane_addr, StoreIntAsElement.sizeA; ring).
    rewrite Haddr_edge_equal.
    assert (Haddr_edge_mask : (( &( "edge_mask" ) ) + equal * (256 * (256 * sizeof(INT)))) =
      IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 equal)
      by (unfold IntArray3.plane_addr, StoreIntAsElement.sizeA; ring).
    rewrite Haddr_edge_mask.
    pose proof (IntArray3.missing_i_merge_to_full ( &( "edge_equal" ) ) equal 8 256 256 ee1 ep ltac:(lia)) as HM_equal.
    change (IntArray2.full (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 equal) 256 256 ep ** IntArray3.missing_i ( &( "edge_equal" ) ) equal 0 8 256 256 ee1 |-- IntArray3.full ( &( "edge_equal" ) ) 8 256 256 (replace_Znth equal ep ee1)) in HM_equal.
    sep_apply_l_atomic HM_equal.
    pose proof (IntArray3.missing_i_merge_to_full ( &( "edge_mask" ) ) equal 8 256 256 em1 mp ltac:(lia)) as HM_mask.
    change (IntArray2.full (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 equal) 256 256 mp ** IntArray3.missing_i ( &( "edge_mask" ) ) equal 0 8 256 256 em1 |-- IntArray3.full ( &( "edge_mask" ) ) 8 256 256 (replace_Znth equal mp em1)) in HM_mask.
    sep_apply_l_atomic HM_mask.
    unfold de', em', ee', ep, mp, d. cancel.
  - split_pures; dump_pre_spatial; try lia.
    exact Hpnew.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_2 : build_transitions_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ n) by (try rewrite PreH5, Z.shiftl_1_l; reflexivity).
  destruct (game_prefix_defaults__bt_append n equal old column de1 em1 ee1
     inhabitant inhabitant PreH22 ltac:(lia) ltac:(lia) ltac:(lia))
     as (Hd & Hm & He & Hmr & Her).
  rewrite Hd, Hm, He, Hmr, Her.
  assert (Hbits : forall r, n - 1 - new_equal <= r < n - 1 ->
    (old / 2 ^ r) mod 2 = (column / 2 ^ (r + 1)) mod 2).
  { intros r Hr. pose proof (PreH21 r ltac:(lia)) as H.
    rewrite (game_bit__bt_append old r ltac:(lia)),
       (game_bit__bt_append column (r + 1) ltac:(lia)) in H. exact H. }
  assert (Hdiff : new_equal < equal ->
    (old / 2 ^ (n - 2 - new_equal)) mod 2 <>
    (column / 2 ^ (n - 1 - new_equal)) mod 2).
  { intros Hne. lia. }
  pose proof (game_table_prefix_append__bt_append n equal old column new_equal
    de1 em1 ee1 PreH22 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH20 ltac:(lia) Hbits Hdiff) as Hpnew.
  set (d := Znth old (Znth equal de1 nil) 0).
  set (de' := replace_Znth equal (replace_Znth old (d + 1) (Znth equal de1 nil)) de1).
  set (mp := replace_Znth old (replace_Znth d column (Znth old (Znth equal em1 nil) nil)) (Znth equal em1 nil)).
  set (ep := replace_Znth old (replace_Znth d new_equal (Znth old (Znth equal ee1 nil) nil)) (Znth equal ee1 nil)).
  set (em' := replace_Znth equal mp em1).
  set (ee' := replace_Znth equal ep ee1).
  change (game_table_prefix n equal old (column + 1) de' em' ee') in Hpnew.
  pose proof (game_table_prefix_degree_bounds__bt_append n equal old (column + 1)
    de' em' ee' inhabitant Hpnew ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hbnew.
  Exists de' em' ee'.
  split_pure_spatial.
  - assert (Haddr_edge_equal : (( &( "edge_equal" ) ) + equal * (256 * (256 * sizeof(INT)))) =
      IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 equal)
      by (unfold IntArray3.plane_addr, StoreIntAsElement.sizeA; ring).
    rewrite Haddr_edge_equal.
    assert (Haddr_edge_mask : (( &( "edge_mask" ) ) + equal * (256 * (256 * sizeof(INT)))) =
      IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 equal)
      by (unfold IntArray3.plane_addr, StoreIntAsElement.sizeA; ring).
    rewrite Haddr_edge_mask.
    pose proof (IntArray3.missing_i_merge_to_full ( &( "edge_equal" ) ) equal 8 256 256 ee1 ep ltac:(lia)) as HM_equal.
    change (IntArray2.full (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 equal) 256 256 ep ** IntArray3.missing_i ( &( "edge_equal" ) ) equal 0 8 256 256 ee1 |-- IntArray3.full ( &( "edge_equal" ) ) 8 256 256 (replace_Znth equal ep ee1)) in HM_equal.
    sep_apply_l_atomic HM_equal.
    pose proof (IntArray3.missing_i_merge_to_full ( &( "edge_mask" ) ) equal 8 256 256 em1 mp ltac:(lia)) as HM_mask.
    change (IntArray2.full (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 equal) 256 256 mp ** IntArray3.missing_i ( &( "edge_mask" ) ) equal 0 8 256 256 em1 |-- IntArray3.full ( &( "edge_mask" ) ) 8 256 256 (replace_Znth equal mp em1)) in HM_mask.
    sep_apply_l_atomic HM_mask.
    unfold de', em', ee', ep, mp, d. cancel.
  - split_pures; dump_pre_spatial; try lia.
    exact Hpnew.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_3 : build_transitions_entail_wit_8_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ n) by (try rewrite PreH6, Z.shiftl_1_l; reflexivity).
  destruct (game_prefix_defaults__bt_append n equal old column de1 em1 ee1
     inhabitant inhabitant PreH23 ltac:(lia) ltac:(lia) ltac:(lia))
     as (Hd & Hm & He & Hmr & Her).
  rewrite Hd, Hm, He, Hmr, Her.
  assert (Hbits : forall r, n - 1 - new_equal <= r < n - 1 ->
    (old / 2 ^ r) mod 2 = (column / 2 ^ (r + 1)) mod 2).
  { intros r Hr. pose proof (PreH22 r ltac:(lia)) as H.
    rewrite (game_bit__bt_append old r ltac:(lia)),
       (game_bit__bt_append column (r + 1) ltac:(lia)) in H. exact H. }
  assert (Hdiff : new_equal < equal ->
    (old / 2 ^ (n - 2 - new_equal)) mod 2 <>
    (column / 2 ^ (n - 1 - new_equal)) mod 2).
  { intros Hne.
    replace (n - 2 - new_equal) with row by lia.
    replace (n - 1 - new_equal) with (row + 1) by lia.
    rewrite <- (game_bit__bt_append old row ltac:(lia)),
      <- (game_bit__bt_append column (row + 1) ltac:(lia)). exact PreH1. }
  pose proof (game_table_prefix_append__bt_append n equal old column new_equal
    de1 em1 ee1 PreH23 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH21 ltac:(lia) Hbits Hdiff) as Hpnew.
  set (d := Znth old (Znth equal de1 nil) 0).
  set (de' := replace_Znth equal (replace_Znth old (d + 1) (Znth equal de1 nil)) de1).
  set (mp := replace_Znth old (replace_Znth d column (Znth old (Znth equal em1 nil) nil)) (Znth equal em1 nil)).
  set (ep := replace_Znth old (replace_Znth d new_equal (Znth old (Znth equal ee1 nil) nil)) (Znth equal ee1 nil)).
  set (em' := replace_Znth equal mp em1).
  set (ee' := replace_Znth equal ep ee1).
  change (game_table_prefix n equal old (column + 1) de' em' ee') in Hpnew.
  pose proof (game_table_prefix_degree_bounds__bt_append n equal old (column + 1)
    de' em' ee' inhabitant Hpnew ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hbnew.
  Exists de' em' ee'.
  split_pure_spatial.
  - assert (Haddr_edge_equal : (( &( "edge_equal" ) ) + equal * (256 * (256 * sizeof(INT)))) =
      IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 equal)
      by (unfold IntArray3.plane_addr, StoreIntAsElement.sizeA; ring).
    rewrite Haddr_edge_equal.
    assert (Haddr_edge_mask : (( &( "edge_mask" ) ) + equal * (256 * (256 * sizeof(INT)))) =
      IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 equal)
      by (unfold IntArray3.plane_addr, StoreIntAsElement.sizeA; ring).
    rewrite Haddr_edge_mask.
    pose proof (IntArray3.missing_i_merge_to_full ( &( "edge_equal" ) ) equal 8 256 256 ee1 ep ltac:(lia)) as HM_equal.
    change (IntArray2.full (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 equal) 256 256 ep ** IntArray3.missing_i ( &( "edge_equal" ) ) equal 0 8 256 256 ee1 |-- IntArray3.full ( &( "edge_equal" ) ) 8 256 256 (replace_Znth equal ep ee1)) in HM_equal.
    sep_apply_l_atomic HM_equal.
    pose proof (IntArray3.missing_i_merge_to_full ( &( "edge_mask" ) ) equal 8 256 256 em1 mp ltac:(lia)) as HM_mask.
    change (IntArray2.full (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 equal) 256 256 mp ** IntArray3.missing_i ( &( "edge_mask" ) ) equal 0 8 256 256 em1 |-- IntArray3.full ( &( "edge_mask" ) ) 8 256 256 (replace_Znth equal mp em1)) in HM_mask.
    sep_apply_l_atomic HM_mask.
    unfold de', em', ee', ep, mp, d. cancel.
  - split_pures; dump_pre_spatial; try lia.
    exact Hpnew.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_4_split_goal_1 : build_transitions_entail_wit_8_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply game_table_skip__bt_row_check; [lia | |exact PreH18].
  intros Horder.
  specialize (Horder row ltac:(lia)).
  rewrite !game_bit_shift_div__bt_row_check in PreH1 by lia.
  lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_4 : build_transitions_entail_wit_8_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_8_4_split_goal_1.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_5_split_goal_1 : build_transitions_entail_wit_8_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply game_table_skip__bt_row_check; [lia | |exact PreH20].
  intros Horder.
  specialize (Horder row ltac:(lia)).
  rewrite !game_bit_shift_div__bt_row_check in PreH2 by lia.
  destruct Horder as [Hle Hdepth]. specialize (Hdepth PreH2). lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_8_5 : build_transitions_entail_wit_8_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_8_5_split_goal_1.
Qed.

Lemma proof_of_build_transitions_entail_wit_9_split_goal_1 : build_transitions_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (game_table_prefix_next_equal__bt_exits n equal old de1 em1 ee1).
  - rewrite <- Z.shiftl_1_l by lia. lia.
  - exact PreH11.
Qed.

Lemma proof_of_build_transitions_entail_wit_9 : build_transitions_entail_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_build_transitions_entail_wit_10_split_goal_1 : build_transitions_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (game_table_prefix_next_old__bt_exits n equal old column de1 em1 ee1).
  - exact PreH11.
  - rewrite <- Z.shiftl_1_l by lia. lia.
  - exact PreH13.
Qed.

Lemma proof_of_build_transitions_entail_wit_10 : build_transitions_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_build_transitions_return_wit_1_split_goal_1 : build_transitions_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (equal = n) by lia.
  subst equal. exact PreH9.
Qed.

Lemma proof_of_build_transitions_return_wit_1 : build_transitions_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_fillings_safety_wit_5_split_goal_1 : count_fillings_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety m ltac:(lia)) as [Hshift Hproduct].
  change (Z.shiftl 1 m <= 2147483647). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_5_split_goal_2 : count_fillings_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety m ltac:(lia)) as [Hshift Hproduct].
  change (-2147483648 <= Z.shiftl 1 m). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_5_split_goal_3 : count_fillings_safety_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_safety_wit_5_split_goal_4 : count_fillings_safety_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_safety_wit_5_split_goal_5 : count_fillings_safety_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_safety_wit_5 : count_fillings_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_5_split_goal_2.
  - Goal_apply proof_of_count_fillings_safety_wit_5_split_goal_3.
  - Goal_apply proof_of_count_fillings_safety_wit_5_split_goal_4.
  - Goal_apply proof_of_count_fillings_safety_wit_5_split_goal_5.
Qed.

Lemma proof_of_count_fillings_safety_wit_7_split_goal_1 : count_fillings_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety n ltac:(lia)) as [Hshift Hproduct].
  change (Z.shiftl 1 n <= 2147483647). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_7_split_goal_2 : count_fillings_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety n ltac:(lia)) as [Hshift Hproduct].
  change (-2147483648 <= Z.shiftl 1 n). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_7_split_goal_3 : count_fillings_safety_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_safety_wit_7_split_goal_4 : count_fillings_safety_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_safety_wit_7_split_goal_5 : count_fillings_safety_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_safety_wit_7 : count_fillings_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_7_split_goal_2.
  - Goal_apply proof_of_count_fillings_safety_wit_7_split_goal_3.
  - Goal_apply proof_of_count_fillings_safety_wit_7_split_goal_4.
  - Goal_apply proof_of_count_fillings_safety_wit_7_split_goal_5.
Qed.

Lemma proof_of_count_fillings_safety_wit_9_split_goal_1 : count_fillings_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety m ltac:(lia)) as [Hshift Hproduct].
  change (m * Z.shiftl 1 m <= 2147483647). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_9_split_goal_2 : count_fillings_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety m ltac:(lia)) as [Hshift Hproduct].
  change (-2147483648 <= m * Z.shiftl 1 m). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_9 : count_fillings_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_count_fillings_safety_wit_10_split_goal_1 : count_fillings_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety n ltac:(lia)) as [Hshift Hproduct].
  change (n * Z.shiftl 1 n <= 2147483647). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_10_split_goal_2 : count_fillings_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (small_shift_product__shift_safety n ltac:(lia)) as [Hshift Hproduct].
  change (-2147483648 <= n * Z.shiftl 1 n). lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_10 : count_fillings_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_count_fillings_safety_wit_69_split_goal_1 : count_fillings_safety_wit_69_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH26 PreH1) as Htarget.
  destruct PreH31 as [Hlen [Hshape Hbounds]].
  set (te := Znth j (Znth mask (Znth equal ee1 inhabitant) inhabitant) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 inhabitant) inhabitant) 0) in *.
  rewrite (read_default_irrelevant__cf_addition_safety nx1 te inhabitant nil ltac:(lia)).
  pose proof (Hbounds te tm ltac:(lia) ltac:(lia)) as [Hcell Hsem].
  lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_69_split_goal_2 : count_fillings_safety_wit_69_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH26 PreH1) as Htarget.
  destruct PreH31 as [Hlen [Hshape Hbounds]].
  set (te := Znth j (Znth mask (Znth equal ee1 inhabitant) inhabitant) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 inhabitant) inhabitant) 0) in *.
  rewrite (read_default_irrelevant__cf_addition_safety nx1 te inhabitant nil ltac:(lia)).
  pose proof (Hbounds te tm ltac:(lia) ltac:(lia)) as [Hcell Hsem].
  lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_69 : count_fillings_safety_wit_69.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_69_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_69_split_goal_2.
Qed.

Lemma proof_of_count_fillings_safety_wit_70_split_goal_1 : count_fillings_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH26 PreH1) as Htarget.
  destruct PreH31 as [Hlen [Hshape Hbounds]].
  set (te := Znth j (Znth mask (Znth equal ee1 inhabitant) inhabitant) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 inhabitant) inhabitant) 0) in *.
  rewrite (read_default_irrelevant__cf_addition_safety nx1 te inhabitant nil ltac:(lia)).
  pose proof (Hbounds te tm ltac:(lia) ltac:(lia)) as [Hcell Hsem].
  lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_70_split_goal_2 : count_fillings_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH26 PreH1) as Htarget.
  destruct PreH31 as [Hlen [Hshape Hbounds]].
  set (te := Znth j (Znth mask (Znth equal ee1 inhabitant) inhabitant) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 inhabitant) inhabitant) 0) in *.
  rewrite (read_default_irrelevant__cf_addition_safety nx1 te inhabitant nil ltac:(lia)).
  pose proof (Hbounds te tm ltac:(lia) ltac:(lia)) as [Hcell Hsem].
  lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_70 : count_fillings_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_count_fillings_safety_wit_103_split_goal_1 : count_fillings_safety_wit_103_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH22 as [Hlen [Hshape [Hbounds Hsem]]].
  pose proof (PreH23 equal mask ltac:(lia)) as Hold.
  pose proof (Hbounds equal mask ltac:(lia) ltac:(lia)) as Hnew.
  rewrite <- (read_default_irrelevant__cf_addition_safety nx1 equal inhabitant nil ltac:(lia)) in Hnew.
  set (newval := Znth mask (Znth equal nx1 inhabitant) 0) in *.
  destruct (read_write_same_or_old__cf_addition_safety inhabitant cu1 equal
    (replace_Znth mask newval (Znth equal cu1 inhabitant))) as [Houter | Houter]; rewrite Houter.
  - destruct (read_write_same_or_old__cf_addition_safety 0 (Znth equal cu1 inhabitant) mask newval) as [Hinner | Hinner]; rewrite Hinner; lia.
  - lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_103_split_goal_2 : count_fillings_safety_wit_103_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH22 as [Hlen [Hshape [Hbounds Hsem]]].
  pose proof (PreH23 equal mask ltac:(lia)) as Hold.
  pose proof (Hbounds equal mask ltac:(lia) ltac:(lia)) as Hnew.
  rewrite <- (read_default_irrelevant__cf_addition_safety nx1 equal inhabitant nil ltac:(lia)) in Hnew.
  set (newval := Znth mask (Znth equal nx1 inhabitant) 0) in *.
  destruct (read_write_same_or_old__cf_addition_safety inhabitant cu1 equal
    (replace_Znth mask newval (Znth equal cu1 inhabitant))) as [Houter | Houter]; rewrite Houter.
  - destruct (read_write_same_or_old__cf_addition_safety 0 (Znth equal cu1 inhabitant) mask newval) as [Hinner | Hinner]; rewrite Hinner; lia.
  - lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_103 : count_fillings_safety_wit_103.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_103_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_103_split_goal_2.
Qed.

Lemma proof_of_count_fillings_safety_wit_104_split_goal_1 : count_fillings_safety_wit_104_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH22 as [Hlen [Hshape [Hbounds Hsem]]].
  pose proof (PreH23 equal mask ltac:(lia)) as Hold.
  pose proof (Hbounds equal mask ltac:(lia) ltac:(lia)) as Hnew.
  rewrite <- (read_default_irrelevant__cf_addition_safety nx1 equal inhabitant nil ltac:(lia)) in Hnew.
  set (newval := Znth mask (Znth equal nx1 inhabitant) 0) in *.
  destruct (read_write_same_or_old__cf_addition_safety inhabitant cu1 equal
    (replace_Znth mask newval (Znth equal cu1 inhabitant))) as [Houter | Houter]; rewrite Houter.
  - destruct (read_write_same_or_old__cf_addition_safety 0 (Znth equal cu1 inhabitant) mask newval) as [Hinner | Hinner]; rewrite Hinner; lia.
  - lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_104_split_goal_2 : count_fillings_safety_wit_104_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH22 as [Hlen [Hshape [Hbounds Hsem]]].
  pose proof (PreH23 equal mask ltac:(lia)) as Hold.
  pose proof (Hbounds equal mask ltac:(lia) ltac:(lia)) as Hnew.
  rewrite <- (read_default_irrelevant__cf_addition_safety nx1 equal inhabitant nil ltac:(lia)) in Hnew.
  set (newval := Znth mask (Znth equal nx1 inhabitant) 0) in *.
  destruct (read_write_same_or_old__cf_addition_safety inhabitant cu1 equal
    (replace_Znth mask newval (Znth equal cu1 inhabitant))) as [Houter | Houter]; rewrite Houter.
  - destruct (read_write_same_or_old__cf_addition_safety 0 (Znth equal cu1 inhabitant) mask newval) as [Hinner | Hinner]; rewrite Hinner; lia.
  - lia.
Qed.

Lemma proof_of_count_fillings_safety_wit_104 : count_fillings_safety_wit_104.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_safety_wit_104_split_goal_1.
  - Goal_apply proof_of_count_fillings_safety_wit_104_split_goal_2.
Qed.

Lemma proof_of_count_fillings_entail_wit_1_1_split_goal_1 : count_fillings_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_fillings_entail_wit_1_1_split_goal_2 : count_fillings_entail_wit_1_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (small_shift__cf_enter_clear m0 ltac:(lia)). lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_1_1_split_goal_3 : count_fillings_entail_wit_1_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (small_shift__cf_enter_clear m0 ltac:(lia)). lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_1_1 : count_fillings_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_entail_wit_1_1_split_goal_1.
  - Goal_apply proof_of_count_fillings_entail_wit_1_1_split_goal_2.
  - Goal_apply proof_of_count_fillings_entail_wit_1_1_split_goal_3.
Qed.

Lemma proof_of_count_fillings_entail_wit_1_2 : count_fillings_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n m.
  pose proof (small_shift__cf_enter_clear n0 ltac:(lia)) as Hshift.
  Left.
  Exists de1 em1 ee1 cu nx.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; lia); try (dump_pre_spatial; intros; lia).
Qed.

Lemma proof_of_count_fillings_entail_wit_4_1 : count_fillings_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial. intros r c Hr. apply PreH14.
    destruct Hr as [[[[Hr0 Hr8] Hc0] Hc256] Hprefix]. repeat split; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_4_2 : count_fillings_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial. intros r c Hr. apply PreH14.
    destruct Hr as [[[[Hr0 Hr8] Hc0] Hc256] Hprefix]. repeat split; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_5_1 : count_fillings_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
    intros r c Hr. split; intros Hcase; [lia | apply PreH12; lia].
Qed.

Lemma proof_of_count_fillings_entail_wit_5_2 : count_fillings_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
    intros r c Hr. split; intros Hcase; [lia | apply PreH12; lia].
Qed.

Lemma proof_of_count_fillings_entail_wit_7_1 : count_fillings_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  prop_apply_p (Hfullshape ( &( "current" ) ) cu1).
  Intros_p HcuShape. destruct HcuShape as [Hculen Hcurows].
  pose proof PreH6 as Hpow. rewrite Z.shiftl_1_l in Hpow.
  assert (Hdone : mask = masks) by lia.
  assert (Hdist : game_distribution n0 1 cu1).
  { apply (game_initial_distribution__cf_initial_distribution n0 cu1 inhabitant);
      [lia | lia | exact Hculen | exact Hcurows |].
    intros r c Hr Hc. specialize (PreH12 r c ltac:(lia)).
    rewrite Hdone, Hpow in PreH12. exact PreH12. }
  pose proof (proj1 (game_single_column_counts__cf_initial_distribution n0 ltac:(lia))) as Hcount.
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
    + change (masks = Z.rem (game_count n0 1) 1000000007).
      rewrite Hcount, Z.rem_mod_nonneg by lia.
      rewrite Z.mod_small by lia. exact Hpow.
    + unfold game_streak. split; [lia | intros w Hw; lia].
Qed.

Lemma proof_of_count_fillings_entail_wit_7_2 : count_fillings_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  prop_apply_p (Hfullshape ( &( "current" ) ) cu1).
  Intros_p HcuShape. destruct HcuShape as [Hculen Hcurows].
  pose proof PreH6 as Hpow. rewrite Z.shiftl_1_l in Hpow.
  assert (Hdone : mask = masks) by lia.
  assert (Hdist : game_distribution m0 1 cu1).
  { apply (game_initial_distribution__cf_initial_distribution m0 cu1 inhabitant);
      [lia | lia | exact Hculen | exact Hcurows |].
    intros r c Hr Hc. specialize (PreH12 r c ltac:(lia)).
    rewrite Hdone, Hpow in PreH12. exact PreH12. }
  pose proof (proj1 (game_single_column_counts__cf_initial_distribution m0 ltac:(lia))) as Hcount.
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
    + change (masks = Z.rem (game_count m0 1) 1000000007).
      rewrite Hcount, Z.rem_mod_nonneg by lia.
      rewrite Z.mod_small by lia. exact Hpow.
    + unfold game_streak. split; [lia | intros w Hw; lia].
Qed.

Lemma proof_of_count_fillings_entail_wit_8_1 : count_fillings_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_count_fillings_entail_wit_8_2 : count_fillings_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_count_fillings_entail_wit_11_1 : count_fillings_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial. intros r c Hr. apply PreH23.
    destruct Hr as [[[[Hr0 Hr8] Hc0] Hc256] Hprefix]. repeat split; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_11_2 : count_fillings_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial. intros r c Hr. apply PreH23.
    destruct Hr as [[[[Hr0 Hr8] Hc0] Hc256] Hprefix]. repeat split; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_12_1 : count_fillings_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape_rec : forall rows x lo hi,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Forall (fun row => Zlength row = 256) rows ”).
  { induction rows as [|row rows IH]; intros x lo hi; simpl.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      prop_apply (IH x (lo + 1) hi).
      Intros. dump_pre_spatial. constructor; assumption. }
  assert (Hshape : forall rows x,
    IntArray2.full x 8 256 rows |--
    “ Forall (fun row => Zlength row = 256) rows ”).
  { intros rows x. apply Hshape_rec. }
  prop_apply (IntArray2.full_Zlength (&( "next_count" )) 8 256 nx1).
  Intros.
  prop_apply (Hshape nx1 (&( "next_count" ))).
  Intros.
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  -
  split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
  dump_pre_spatial.
  eapply game_accumulation_zero__cf_accumulation_start; [eassumption|eassumption|].
  intros e a He Ha. apply PreH21. repeat split; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_12_2 : count_fillings_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape_rec : forall rows x lo hi,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Forall (fun row => Zlength row = 256) rows ”).
  { induction rows as [|row rows IH]; intros x lo hi; simpl.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      prop_apply (IH x (lo + 1) hi).
      Intros. dump_pre_spatial. constructor; assumption. }
  assert (Hshape : forall rows x,
    IntArray2.full x 8 256 rows |--
    “ Forall (fun row => Zlength row = 256) rows ”).
  { intros rows x. apply Hshape_rec. }
  prop_apply (IntArray2.full_Zlength (&( "next_count" )) 8 256 nx1).
  Intros.
  prop_apply (Hshape nx1 (&( "next_count" ))).
  Intros.
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  -
  split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
  dump_pre_spatial.
  eapply game_accumulation_zero__cf_accumulation_start; [eassumption|eassumption|].
  intros e a He Ha. apply PreH21. repeat split; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_14_1 : count_fillings_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ m0).
  { rewrite PreH7. rewrite Z.shiftl_1_l by lia. reflexivity. }
  pose proof (game_table_bounds__cf_accumulation_start m0 de1 em1 ee1 equal mask inhabitant inhabitant PreH25 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hdegree Hedge].
  pose proof PreH23 as Hdist.
  unfold game_distribution in Hdist.
  destruct Hdist as [Hlen [_ [Hrange _]]].
  assert (Hval : 0 <= Znth mask (Znth equal cu1 inhabitant) 0 < 1000000007).
  { rewrite (Znth_indep cu1 equal inhabitant nil) by lia. apply Hrange; lia. }
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  -
  split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_count_fillings_entail_wit_14_2 : count_fillings_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ n0).
  { rewrite PreH7. rewrite Z.shiftl_1_l by lia. reflexivity. }
  pose proof (game_table_bounds__cf_accumulation_start n0 de1 em1 ee1 equal mask inhabitant inhabitant PreH25 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hdegree Hedge].
  pose proof PreH23 as Hdist.
  unfold game_distribution in Hdist.
  destruct Hdist as [Hlen [_ [Hrange _]]].
  assert (Hval : 0 <= Znth mask (Znth equal cu1 inhabitant) 0 < 1000000007).
  { rewrite (Znth_indep cu1 equal inhabitant nil) by lia. apply Hrange; lia. }
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. repeat progress cancel.
  -
  split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_count_fillings_entail_wit_15_1 : count_fillings_entail_wit_15_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ m0).
  { rewrite PreH7. apply Z_shiftl_1_pow__cf_edge_update. lia. }
  pose proof PreH33 as Hshape.
  destruct Hshape as [Hdlen [Hdrows [Hmlen [Hmrows [Helen [Herows Htable]]]]]].
  pose proof PreH31 as Hcshape. destruct Hcshape as [Hclen Hcshape].
  pose proof PreH32 as Hnshape. destruct Hnshape as [Hnxlen [Hnxrows Hnxbody]].
  assert (Hd : Znth equal de1 inhabitant = Znth equal de1 nil).
  { apply nth_default__cf_edge_update. rewrite Hdlen. lia. }
  assert (Hcu : Znth equal cu1 inhabitant = Znth equal cu1 nil).
  { apply nth_default__cf_edge_update. rewrite Hclen. lia. }
  assert (Hem : Znth mask (Znth equal em1 inhabitant) inhabitant =
    Znth mask (Znth equal em1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  assert (Hee : Znth mask (Znth equal ee1 inhabitant) inhabitant =
    Znth mask (Znth equal ee1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  rewrite Hd, Hem, Hee, Hcu in *.
  set (te := Znth j (Znth mask (Znth equal ee1 nil) nil) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 nil) nil) 0) in *.
  pose proof (PreH27 PreH2) as [[[Htm0 Htm] Hte0] Hte].
  assert (Hnx : Znth te nx1 inhabitant = Znth te nx1 nil).
  { apply nth_default__cf_edge_update. rewrite Hnxlen. lia. }
  rewrite Hnx in *.
  assert (Hte8 : 0 <= te < 8) by lia.
  assert (Htm256 : 0 <= tm < 256) by lia.
  destruct (Hnxbody te tm Hte8 Htm256) as [Htarget Htargetval].
  assert (Hmod : (Znth tm (Znth te nx1 nil) 0 + ways) mod 1000000007 =
    (Znth tm (Znth te nx1 nil) 0 + ways) - 1000000007).
  { apply mod_wrap__cf_edge_update; lia. }
  pose proof (game_accumulation_edge_update__cf_edge_update m0 equal mask j
    cu1 nx1 de1 em1 ee1 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(change (0 <= te < m0); lia)
    ltac:(change (0 <= tm < 2 ^ m0); lia) PreH32) as Hstep.
  fold te tm in Hstep.
  rewrite <- PreH28, Hmod in Hstep.
  Left.
  Exists de1 em1 ee1 cu1 (replace_Znth te (replace_Znth tm ((Znth tm (Znth te nx1 nil) 0 + ways) - 1000000007)
    (Znth te nx1 nil)) nx1).
  rewrite Hd, Hem, Hee, Hcu.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> m0);
    try cancel (&( "m" ) # Int |-> n0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    all: try solve [dump_pre_spatial; exact Hstep].
    dump_pre_spatial. intro Hguard. rewrite Hpow.
    eapply game_table_next_edge_bounds__cf_edge_update; eauto; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_15_2 : count_fillings_entail_wit_15_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ n0).
  { rewrite PreH7. apply Z_shiftl_1_pow__cf_edge_update. lia. }
  pose proof PreH33 as Hshape.
  destruct Hshape as [Hdlen [Hdrows [Hmlen [Hmrows [Helen [Herows Htable]]]]]].
  pose proof PreH31 as Hcshape. destruct Hcshape as [Hclen Hcshape].
  pose proof PreH32 as Hnshape. destruct Hnshape as [Hnxlen [Hnxrows Hnxbody]].
  assert (Hd : Znth equal de1 inhabitant = Znth equal de1 nil).
  { apply nth_default__cf_edge_update. rewrite Hdlen. lia. }
  assert (Hcu : Znth equal cu1 inhabitant = Znth equal cu1 nil).
  { apply nth_default__cf_edge_update. rewrite Hclen. lia. }
  assert (Hem : Znth mask (Znth equal em1 inhabitant) inhabitant =
    Znth mask (Znth equal em1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  assert (Hee : Znth mask (Znth equal ee1 inhabitant) inhabitant =
    Znth mask (Znth equal ee1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  rewrite Hd, Hem, Hee, Hcu in *.
  set (te := Znth j (Znth mask (Znth equal ee1 nil) nil) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 nil) nil) 0) in *.
  pose proof (PreH27 PreH2) as [[[Htm0 Htm] Hte0] Hte].
  assert (Hnx : Znth te nx1 inhabitant = Znth te nx1 nil).
  { apply nth_default__cf_edge_update. rewrite Hnxlen. lia. }
  rewrite Hnx in *.
  assert (Hte8 : 0 <= te < 8) by lia.
  assert (Htm256 : 0 <= tm < 256) by lia.
  destruct (Hnxbody te tm Hte8 Htm256) as [Htarget Htargetval].
  assert (Hmod : (Znth tm (Znth te nx1 nil) 0 + ways) mod 1000000007 =
    (Znth tm (Znth te nx1 nil) 0 + ways) - 1000000007).
  { apply mod_wrap__cf_edge_update; lia. }
  pose proof (game_accumulation_edge_update__cf_edge_update n0 equal mask j
    cu1 nx1 de1 em1 ee1 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(change (0 <= te < n0); lia)
    ltac:(change (0 <= tm < 2 ^ n0); lia) PreH32) as Hstep.
  fold te tm in Hstep.
  rewrite <- PreH28, Hmod in Hstep.
  Right.
  Exists de1 em1 ee1 cu1 (replace_Znth te (replace_Znth tm ((Znth tm (Znth te nx1 nil) 0 + ways) - 1000000007)
    (Znth te nx1 nil)) nx1).
  rewrite Hd, Hem, Hee, Hcu.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> n0);
    try cancel (&( "m" ) # Int |-> m0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    all: try solve [dump_pre_spatial; exact Hstep].
    dump_pre_spatial. intro Hguard. rewrite Hpow.
    eapply game_table_next_edge_bounds__cf_edge_update; eauto; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_15_3 : count_fillings_entail_wit_15_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ m0).
  { rewrite PreH7. apply Z_shiftl_1_pow__cf_edge_update. lia. }
  pose proof PreH33 as Hshape.
  destruct Hshape as [Hdlen [Hdrows [Hmlen [Hmrows [Helen [Herows Htable]]]]]].
  pose proof PreH31 as Hcshape. destruct Hcshape as [Hclen Hcshape].
  pose proof PreH32 as Hnshape. destruct Hnshape as [Hnxlen [Hnxrows Hnxbody]].
  assert (Hd : Znth equal de1 inhabitant = Znth equal de1 nil).
  { apply nth_default__cf_edge_update. rewrite Hdlen. lia. }
  assert (Hcu : Znth equal cu1 inhabitant = Znth equal cu1 nil).
  { apply nth_default__cf_edge_update. rewrite Hclen. lia. }
  assert (Hem : Znth mask (Znth equal em1 inhabitant) inhabitant =
    Znth mask (Znth equal em1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  assert (Hee : Znth mask (Znth equal ee1 inhabitant) inhabitant =
    Znth mask (Znth equal ee1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  rewrite Hd, Hem, Hee, Hcu in *.
  set (te := Znth j (Znth mask (Znth equal ee1 nil) nil) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 nil) nil) 0) in *.
  pose proof (PreH27 PreH2) as [[[Htm0 Htm] Hte0] Hte].
  assert (Hnx : Znth te nx1 inhabitant = Znth te nx1 nil).
  { apply nth_default__cf_edge_update. rewrite Hnxlen. lia. }
  rewrite Hnx in *.
  assert (Hte8 : 0 <= te < 8) by lia.
  assert (Htm256 : 0 <= tm < 256) by lia.
  destruct (Hnxbody te tm Hte8 Htm256) as [Htarget Htargetval].
  assert (Hmod : (Znth tm (Znth te nx1 nil) 0 + ways) mod 1000000007 =
    Znth tm (Znth te nx1 nil) 0 + ways).
  { apply mod_no_wrap__cf_edge_update; lia. }
  pose proof (game_accumulation_edge_update__cf_edge_update m0 equal mask j
    cu1 nx1 de1 em1 ee1 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(change (0 <= te < m0); lia)
    ltac:(change (0 <= tm < 2 ^ m0); lia) PreH32) as Hstep.
  fold te tm in Hstep.
  rewrite <- PreH28, Hmod in Hstep.
  Left.
  Exists de1 em1 ee1 cu1 (replace_Znth te (replace_Znth tm (Znth tm (Znth te nx1 nil) 0 + ways)
    (Znth te nx1 nil)) nx1).
  rewrite Hd, Hem, Hee, Hcu.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> m0);
    try cancel (&( "m" ) # Int |-> n0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    all: try solve [dump_pre_spatial; exact Hstep].
    dump_pre_spatial. intro Hguard. rewrite Hpow.
    eapply game_table_next_edge_bounds__cf_edge_update; eauto; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_15_4 : count_fillings_entail_wit_15_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpow : masks = 2 ^ n0).
  { rewrite PreH7. apply Z_shiftl_1_pow__cf_edge_update. lia. }
  pose proof PreH33 as Hshape.
  destruct Hshape as [Hdlen [Hdrows [Hmlen [Hmrows [Helen [Herows Htable]]]]]].
  pose proof PreH31 as Hcshape. destruct Hcshape as [Hclen Hcshape].
  pose proof PreH32 as Hnshape. destruct Hnshape as [Hnxlen [Hnxrows Hnxbody]].
  assert (Hd : Znth equal de1 inhabitant = Znth equal de1 nil).
  { apply nth_default__cf_edge_update. rewrite Hdlen. lia. }
  assert (Hcu : Znth equal cu1 inhabitant = Znth equal cu1 nil).
  { apply nth_default__cf_edge_update. rewrite Hclen. lia. }
  assert (Hem : Znth mask (Znth equal em1 inhabitant) inhabitant =
    Znth mask (Znth equal em1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  assert (Hee : Znth mask (Znth equal ee1 inhabitant) inhabitant =
    Znth mask (Znth equal ee1 nil) nil).
  { apply game_3d_default__cf_edge_update; auto; lia. }
  rewrite Hd, Hem, Hee, Hcu in *.
  set (te := Znth j (Znth mask (Znth equal ee1 nil) nil) 0) in *.
  set (tm := Znth j (Znth mask (Znth equal em1 nil) nil) 0) in *.
  pose proof (PreH27 PreH2) as [[[Htm0 Htm] Hte0] Hte].
  assert (Hnx : Znth te nx1 inhabitant = Znth te nx1 nil).
  { apply nth_default__cf_edge_update. rewrite Hnxlen. lia. }
  rewrite Hnx in *.
  assert (Hte8 : 0 <= te < 8) by lia.
  assert (Htm256 : 0 <= tm < 256) by lia.
  destruct (Hnxbody te tm Hte8 Htm256) as [Htarget Htargetval].
  assert (Hmod : (Znth tm (Znth te nx1 nil) 0 + ways) mod 1000000007 =
    Znth tm (Znth te nx1 nil) 0 + ways).
  { apply mod_no_wrap__cf_edge_update; lia. }
  pose proof (game_accumulation_edge_update__cf_edge_update n0 equal mask j
    cu1 nx1 de1 em1 ee1 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(change (0 <= te < n0); lia)
    ltac:(change (0 <= tm < 2 ^ n0); lia) PreH32) as Hstep.
  fold te tm in Hstep.
  rewrite <- PreH28, Hmod in Hstep.
  Right.
  Exists de1 em1 ee1 cu1 (replace_Znth te (replace_Znth tm (Znth tm (Znth te nx1 nil) 0 + ways)
    (Znth te nx1 nil)) nx1).
  rewrite Hd, Hem, Hee, Hcu.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> n0);
    try cancel (&( "m" ) # Int |-> m0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    all: try solve [dump_pre_spatial; exact Hstep].
    dump_pre_spatial. intro Hguard. rewrite Hpow.
    eapply game_table_next_edge_bounds__cf_edge_update; eauto; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_16_1 : count_fillings_entail_wit_16_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> m0);
    try cancel (&( "m" ) # Int |-> n0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    assert (Hd : Znth equal de1 inhabitant = Znth equal de1 nil).
    { apply nth_default__cf_accumulation_boundaries.
      destruct PreH32 as [Hlen _]. rewrite Hlen. lia. }
    rewrite Hd in PreH1.
    apply game_accumulation_congr__cf_accumulation_boundaries
      with (equal1 := equal) (mask1 := mask) (edge1 := j).
    + assumption.
    + intros e a He Ha.
      apply game_predecessor_sum_edge_full__cf_accumulation_boundaries.
      * assumption.
      * lia.
      * exact He.
      * exact Ha.
Qed.

Lemma proof_of_count_fillings_entail_wit_16_2 : count_fillings_entail_wit_16_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> n0);
    try cancel (&( "m" ) # Int |-> m0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    assert (Hd : Znth equal de1 inhabitant = Znth equal de1 nil).
    { apply nth_default__cf_accumulation_boundaries.
      destruct PreH32 as [Hlen _]. rewrite Hlen. lia. }
    rewrite Hd in PreH1.
    apply game_accumulation_congr__cf_accumulation_boundaries
      with (equal1 := equal) (mask1 := mask) (edge1 := j).
    + assumption.
    + intros e a He Ha.
      apply game_predecessor_sum_edge_full__cf_accumulation_boundaries.
      * assumption.
      * lia.
      * exact He.
      * exact Ha.
Qed.

Lemma proof_of_count_fillings_entail_wit_16_3 : count_fillings_entail_wit_16_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> m0);
    try cancel (&( "m" ) # Int |-> n0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    assert (Hd : Znth equal cu1 inhabitant = Znth equal cu1 nil).
    { apply nth_default__cf_accumulation_boundaries.
      destruct PreH23 as [Hlen _]. rewrite Hlen. lia. }
    rewrite Hd in PreH1.
    apply game_accumulation_congr__cf_accumulation_boundaries
      with (equal1 := equal) (mask1 := mask) (edge1 := 0).
    + assumption.
    + intros e a He Ha.
      apply game_predecessor_sum_zero_skip__cf_accumulation_boundaries.
      * lia.
      * assumption.
      * exact He.
      * exact Ha.
Qed.

Lemma proof_of_count_fillings_entail_wit_16_4 : count_fillings_entail_wit_16_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> n0);
    try cancel (&( "m" ) # Int |-> m0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    assert (Hd : Znth equal cu1 inhabitant = Znth equal cu1 nil).
    { apply nth_default__cf_accumulation_boundaries.
      destruct PreH23 as [Hlen _]. rewrite Hlen. lia. }
    rewrite Hd in PreH1.
    apply game_accumulation_congr__cf_accumulation_boundaries
      with (equal1 := equal) (mask1 := mask) (edge1 := 0).
    + assumption.
    + intros e a He Ha.
      apply game_predecessor_sum_zero_skip__cf_accumulation_boundaries.
      * lia.
      * assumption.
      * exact He.
      * exact Ha.
Qed.

Lemma proof_of_count_fillings_entail_wit_17_1 : count_fillings_entail_wit_17_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> m0);
    try cancel (&( "m" ) # Int |-> n0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    apply game_accumulation_congr__cf_accumulation_boundaries
      with (equal1 := equal) (mask1 := mask) (edge1 := 0).
    + exact PreH23.
    + intros e a He Ha.
      apply game_predecessor_sum_advance__cf_accumulation_boundaries.
      * rewrite <- Z_shiftl_1_pow__cf_accumulation_boundaries by lia. lia.
      * exact He.
      * exact Ha.
Qed.

Lemma proof_of_count_fillings_entail_wit_17_2 : count_fillings_entail_wit_17_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc;
    try cancel (IntArray3.full &( "edge_equal" ) 8 256 256 ee1);
    try cancel (IntArray3.full &( "edge_mask" ) 8 256 256 em1);
    try cancel (IntArray2.full &( "degree" ) 8 256 de1);
    try cancel (&( "n" ) # Int |-> n0);
    try cancel (&( "m" ) # Int |-> m0);
    try cancel (IntArray2.full &( "current" ) 8 256 cu1);
    try cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; auto].
    all: try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    apply game_accumulation_congr__cf_accumulation_boundaries
      with (equal1 := equal) (mask1 := mask) (edge1 := 0).
    + assumption.
    + intros e a He Ha.
      apply game_predecessor_sum_advance__cf_accumulation_boundaries.
      * rewrite <- Z_shiftl_1_pow__cf_accumulation_boundaries by lia. lia.
      * exact He.
      * exact Ha.
Qed.

Lemma proof_of_count_fillings_entail_wit_18_1 : count_fillings_entail_wit_18_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hequal : equal = m0) by lia. subst equal.
  assert (Hnewdist : game_distribution m0 width nx1).
  { eapply game_accumulation_full_to_distribution__cf_distribution;
      [lia | lia | eassumption | eassumption | eassumption]. }
  match goal with
  | Hd : game_distribution m0 (width - 1) cu1 |- _ =>
      pose proof (proj1 Hd) as Hculen;
      pose proof (proj1 (proj2 (proj2 Hd))) as Hcubounds
  end.
  Left. Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial; [sepcon_assoc_change; cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  all: try solve [intros r c Hr; rewrite (Znth_indep cu1 r _ nil) by lia; apply Hcubounds; lia].
  all: try solve [intros; lia].
  all: try solve [symmetry; apply game_partial_total_zero__cf_distribution].
Qed.

Lemma proof_of_count_fillings_entail_wit_18_2 : count_fillings_entail_wit_18_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hequal : equal = n0) by lia. subst equal.
  assert (Hnewdist : game_distribution n0 width nx1).
  { eapply game_accumulation_full_to_distribution__cf_distribution;
      [lia | lia | eassumption | eassumption | eassumption]. }
  match goal with
  | Hd : game_distribution n0 (width - 1) cu1 |- _ =>
      pose proof (proj1 Hd) as Hculen;
      pose proof (proj1 (proj2 (proj2 Hd))) as Hcubounds
  end.
  Right. Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial; [sepcon_assoc_change; cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  all: try solve [intros r c Hr; rewrite (Znth_indep cu1 r _ nil) by lia; apply Hcubounds; lia].
  all: try solve [intros; lia].
  all: try solve [symmetry; apply game_partial_total_zero__cf_distribution].
Qed.

Lemma proof_of_count_fillings_entail_wit_20_1 : count_fillings_entail_wit_20_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hr. apply PreH24. intuition lia.
    + rewrite PreH27.
      assert (mask = masks) by lia.
      subst mask. rewrite PreH6, Z.shiftl_1_l by lia.
      apply game_partial_total_row_boundary__cf_copy_boundaries.
Qed.

Lemma proof_of_count_fillings_entail_wit_20_2 : count_fillings_entail_wit_20_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hr. apply PreH24. intuition lia.
    + rewrite PreH27.
      assert (mask = masks) by lia.
      subst mask. rewrite PreH6, Z.shiftl_1_l by lia.
      apply game_partial_total_row_boundary__cf_copy_boundaries.
Qed.

Lemma proof_of_count_fillings_entail_wit_21_1 : count_fillings_entail_wit_21_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (updated := replace_Znth equal
    (replace_Znth mask (Znth mask (Znth equal nx1 inhabitant) 0)
      (Znth equal cu1 inhabitant)) cu1) in *.
  prop_apply_p (IntArray2.full_Zlength (&("current")) 8 256 updated).
  Intros_p Hlen.
  unfold updated in Hlen. rewrite Zlength_replace_Znth in Hlen.
  add_pure (Zlength (Znth equal updated nil) = 256) as Hrow.
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i (&("current")) equal 8 256 updated).
    { dump_pre_spatial. lia. }
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr (&("current")) 256 equal) 256 (Znth equal updated nil)).
    Intros_p Hactive. dump_pre_spatial. exact Hactive. }
  unfold updated in Hrow.
  rewrite Znth_replace_Znth_Same in Hrow by lia.
  rewrite Zlength_replace_Znth in Hrow.
  assert (Hnxlen : Zlength nx1 = 8).
  { unfold game_distribution in PreH23. tauto. }
  assert (Hnxread : Znth mask (Znth equal nx1 inhabitant) 0 =
    Znth mask (Znth equal nx1 nil) 0).
  { rewrite (Znth_indep nx1 equal inhabitant nil) by lia. reflexivity. }
  assert (Hnxbound : 0 <= Znth mask (Znth equal nx1 inhabitant) 0 < 1000000007).
  { rewrite Hnxread. destruct PreH23 as [_ [_ [Hr _]]]. apply Hr; lia. }
  assert (Hread : Znth mask (Znth equal updated inhabitant) 0 =
    Znth mask (Znth equal nx1 inhabitant) 0).
  { unfold updated. rewrite !Znth_replace_Znth_Same by lia. reflexivity. }
  pose proof (game_update_range__cf_copy_update cu1 inhabitant equal mask
    (Znth mask (Znth equal nx1 inhabitant) 0)
    Hlen Hrow ltac:(lia) ltac:(lia) Hnxbound
    ltac:(intros r c Hr Hc; apply PreH24; lia)) as Hbounds.
  fold updated in Hbounds.
  pose proof (game_copy_cell_preserves_prefix__cf_copy_update m0 masks cu1 nx1
    inhabitant equal mask ltac:(lia) ltac:(lia) Hlen Hrow
    ltac:(lia) ltac:(lia)
    ltac:(intros r c Hr Hc Hp; apply PreH25; lia)) as Hprefix.
  fold updated in Hprefix.
  assert (Hmaskpow : masks = 2 ^ m0).
  { rewrite PreH7. rewrite Z.shiftl_mul_pow2 by lia. ring. }
  assert (Htotalnext : game_partial_total m0 equal (mask+1) nx1 =
    (total + Znth mask (Znth equal nx1 inhabitant) 0) mod 1000000007).
  { rewrite game_partial_total_cell_step__cf_copy_update by lia.
    rewrite <- PreH28, <- Hnxread. reflexivity. }
  rewrite Hread in *.
  Left.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc. apply Hbounds; lia.
    + intros r c Hrc. apply Hprefix; lia.
    + rewrite Htotalnext. symmetry. apply game_mod_wrap__cf_copy_update; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_21_2 : count_fillings_entail_wit_21_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (updated := replace_Znth equal
    (replace_Znth mask (Znth mask (Znth equal nx1 inhabitant) 0)
      (Znth equal cu1 inhabitant)) cu1) in *.
  prop_apply_p (IntArray2.full_Zlength (&("current")) 8 256 updated).
  Intros_p Hlen.
  unfold updated in Hlen. rewrite Zlength_replace_Znth in Hlen.
  add_pure (Zlength (Znth equal updated nil) = 256) as Hrow.
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i (&("current")) equal 8 256 updated).
    { dump_pre_spatial. lia. }
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr (&("current")) 256 equal) 256 (Znth equal updated nil)).
    Intros_p Hactive. dump_pre_spatial. exact Hactive. }
  unfold updated in Hrow.
  rewrite Znth_replace_Znth_Same in Hrow by lia.
  rewrite Zlength_replace_Znth in Hrow.
  assert (Hnxlen : Zlength nx1 = 8).
  { unfold game_distribution in PreH23. tauto. }
  assert (Hnxread : Znth mask (Znth equal nx1 inhabitant) 0 =
    Znth mask (Znth equal nx1 nil) 0).
  { rewrite (Znth_indep nx1 equal inhabitant nil) by lia. reflexivity. }
  assert (Hnxbound : 0 <= Znth mask (Znth equal nx1 inhabitant) 0 < 1000000007).
  { rewrite Hnxread. destruct PreH23 as [_ [_ [Hr _]]]. apply Hr; lia. }
  assert (Hread : Znth mask (Znth equal updated inhabitant) 0 =
    Znth mask (Znth equal nx1 inhabitant) 0).
  { unfold updated. rewrite !Znth_replace_Znth_Same by lia. reflexivity. }
  pose proof (game_update_range__cf_copy_update cu1 inhabitant equal mask
    (Znth mask (Znth equal nx1 inhabitant) 0)
    Hlen Hrow ltac:(lia) ltac:(lia) Hnxbound
    ltac:(intros r c Hr Hc; apply PreH24; lia)) as Hbounds.
  fold updated in Hbounds.
  pose proof (game_copy_cell_preserves_prefix__cf_copy_update n0 masks cu1 nx1
    inhabitant equal mask ltac:(lia) ltac:(lia) Hlen Hrow
    ltac:(lia) ltac:(lia)
    ltac:(intros r c Hr Hc Hp; apply PreH25; lia)) as Hprefix.
  fold updated in Hprefix.
  assert (Hmaskpow : masks = 2 ^ n0).
  { rewrite PreH7. rewrite Z.shiftl_mul_pow2 by lia. ring. }
  assert (Htotalnext : game_partial_total n0 equal (mask+1) nx1 =
    (total + Znth mask (Znth equal nx1 inhabitant) 0) mod 1000000007).
  { rewrite game_partial_total_cell_step__cf_copy_update by lia.
    rewrite <- PreH28, <- Hnxread. reflexivity. }
  rewrite Hread in *.
  Right.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc. apply Hbounds; lia.
    + intros r c Hrc. apply Hprefix; lia.
    + rewrite Htotalnext. symmetry. apply game_mod_wrap__cf_copy_update; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_21_3 : count_fillings_entail_wit_21_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (updated := replace_Znth equal
    (replace_Znth mask (Znth mask (Znth equal nx1 inhabitant) 0)
      (Znth equal cu1 inhabitant)) cu1) in *.
  prop_apply_p (IntArray2.full_Zlength (&("current")) 8 256 updated).
  Intros_p Hlen.
  unfold updated in Hlen. rewrite Zlength_replace_Znth in Hlen.
  add_pure (Zlength (Znth equal updated nil) = 256) as Hrow.
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i (&("current")) equal 8 256 updated).
    { dump_pre_spatial. lia. }
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr (&("current")) 256 equal) 256 (Znth equal updated nil)).
    Intros_p Hactive. dump_pre_spatial. exact Hactive. }
  unfold updated in Hrow.
  rewrite Znth_replace_Znth_Same in Hrow by lia.
  rewrite Zlength_replace_Znth in Hrow.
  assert (Hnxlen : Zlength nx1 = 8).
  { unfold game_distribution in PreH23. tauto. }
  assert (Hnxread : Znth mask (Znth equal nx1 inhabitant) 0 =
    Znth mask (Znth equal nx1 nil) 0).
  { rewrite (Znth_indep nx1 equal inhabitant nil) by lia. reflexivity. }
  assert (Hnxbound : 0 <= Znth mask (Znth equal nx1 inhabitant) 0 < 1000000007).
  { rewrite Hnxread. destruct PreH23 as [_ [_ [Hr _]]]. apply Hr; lia. }
  assert (Hread : Znth mask (Znth equal updated inhabitant) 0 =
    Znth mask (Znth equal nx1 inhabitant) 0).
  { unfold updated. rewrite !Znth_replace_Znth_Same by lia. reflexivity. }
  pose proof (game_update_range__cf_copy_update cu1 inhabitant equal mask
    (Znth mask (Znth equal nx1 inhabitant) 0)
    Hlen Hrow ltac:(lia) ltac:(lia) Hnxbound
    ltac:(intros r c Hr Hc; apply PreH24; lia)) as Hbounds.
  fold updated in Hbounds.
  pose proof (game_copy_cell_preserves_prefix__cf_copy_update m0 masks cu1 nx1
    inhabitant equal mask ltac:(lia) ltac:(lia) Hlen Hrow
    ltac:(lia) ltac:(lia)
    ltac:(intros r c Hr Hc Hp; apply PreH25; lia)) as Hprefix.
  fold updated in Hprefix.
  assert (Hmaskpow : masks = 2 ^ m0).
  { rewrite PreH7. rewrite Z.shiftl_mul_pow2 by lia. ring. }
  assert (Htotalnext : game_partial_total m0 equal (mask+1) nx1 =
    (total + Znth mask (Znth equal nx1 inhabitant) 0) mod 1000000007).
  { rewrite game_partial_total_cell_step__cf_copy_update by lia.
    rewrite <- PreH28, <- Hnxread. reflexivity. }
  rewrite Hread in *.
  Left.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc. apply Hbounds; lia.
    + intros r c Hrc. apply Hprefix; lia.
    + rewrite Htotalnext. symmetry. apply Z.mod_small. lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_21_4 : count_fillings_entail_wit_21_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (updated := replace_Znth equal
    (replace_Znth mask (Znth mask (Znth equal nx1 inhabitant) 0)
      (Znth equal cu1 inhabitant)) cu1) in *.
  prop_apply_p (IntArray2.full_Zlength (&("current")) 8 256 updated).
  Intros_p Hlen.
  unfold updated in Hlen. rewrite Zlength_replace_Znth in Hlen.
  add_pure (Zlength (Znth equal updated nil) = 256) as Hrow.
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i (&("current")) equal 8 256 updated).
    { dump_pre_spatial. lia. }
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr (&("current")) 256 equal) 256 (Znth equal updated nil)).
    Intros_p Hactive. dump_pre_spatial. exact Hactive. }
  unfold updated in Hrow.
  rewrite Znth_replace_Znth_Same in Hrow by lia.
  rewrite Zlength_replace_Znth in Hrow.
  assert (Hnxlen : Zlength nx1 = 8).
  { unfold game_distribution in PreH23. tauto. }
  assert (Hnxread : Znth mask (Znth equal nx1 inhabitant) 0 =
    Znth mask (Znth equal nx1 nil) 0).
  { rewrite (Znth_indep nx1 equal inhabitant nil) by lia. reflexivity. }
  assert (Hnxbound : 0 <= Znth mask (Znth equal nx1 inhabitant) 0 < 1000000007).
  { rewrite Hnxread. destruct PreH23 as [_ [_ [Hr _]]]. apply Hr; lia. }
  assert (Hread : Znth mask (Znth equal updated inhabitant) 0 =
    Znth mask (Znth equal nx1 inhabitant) 0).
  { unfold updated. rewrite !Znth_replace_Znth_Same by lia. reflexivity. }
  pose proof (game_update_range__cf_copy_update cu1 inhabitant equal mask
    (Znth mask (Znth equal nx1 inhabitant) 0)
    Hlen Hrow ltac:(lia) ltac:(lia) Hnxbound
    ltac:(intros r c Hr Hc; apply PreH24; lia)) as Hbounds.
  fold updated in Hbounds.
  pose proof (game_copy_cell_preserves_prefix__cf_copy_update n0 masks cu1 nx1
    inhabitant equal mask ltac:(lia) ltac:(lia) Hlen Hrow
    ltac:(lia) ltac:(lia)
    ltac:(intros r c Hr Hc Hp; apply PreH25; lia)) as Hprefix.
  fold updated in Hprefix.
  assert (Hmaskpow : masks = 2 ^ n0).
  { rewrite PreH7. rewrite Z.shiftl_mul_pow2 by lia. ring. }
  assert (Htotalnext : game_partial_total n0 equal (mask+1) nx1 =
    (total + Znth mask (Znth equal nx1 inhabitant) 0) mod 1000000007).
  { rewrite game_partial_total_cell_step__cf_copy_update by lia.
    rewrite <- PreH28, <- Hnxread. reflexivity. }
  rewrite Hread in *.
  Right.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc. apply Hbounds; lia.
    + intros r c Hrc. apply Hprefix; lia.
    + rewrite Htotalnext. symmetry. apply Z.mod_small. lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_22_1 : count_fillings_entail_wit_22_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia|constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia|constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  prop_apply_p (Hfullshape ( &( "current" ) ) cu1).
  Intros_p HcuShape.
  destruct HcuShape as [Hculen Hcurows].
  assert (Hequal : equal = m0) by lia.
  subst equal.
  pose proof PreH8 as Hmasks.
  rewrite Z.shiftl_1_l in Hmasks.
  pose proof PreH22 as [Hnxlen _].
  assert (Hcopy : game_distribution m0 width cu1).
  { eapply (game_distribution_copy__cf_streak_loop m0 width nx1 cu1);
      [exact PreH22|exact Hculen|exact Hcurows| |].
    - intros e a He Ha.
      specialize (PreH23 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)) in PreH23.
      exact PreH23.
    - intros e a He Ha.
      specialize (PreH24 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)),
        (game_Znth_default__cf_streak_loop _ nx1 e inhabitant (@nil Z) ltac:(lia)) in PreH24.
      exact PreH24. }
  assert (Htotal : total = game_count m0 width mod 1000000007).
  { rewrite PreH27. apply game_distribution_total__cf_streak_loop; [lia|lia|exact PreH22]. }
  rewrite (game_count_rem_mod__cf_streak_loop m0 (width - 1)) in PreH16.
  rewrite (game_rem_mod_nonneg__cf_streak_loop (answer * 3) 1000000007 ltac:(nia) ltac:(lia)) in PreH2.
  assert (Hstreak : game_streak m0 width (streak + 1)).
  { apply game_streak_step__cf_streak_loop; [exact PreH17|].
    rewrite <- Htotal, <- PreH16. exact PreH2. }
  replace (width + 1 - 1) with width by lia.
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  rewrite (game_count_rem_mod__cf_streak_loop m0 width).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_22_2 : count_fillings_entail_wit_22_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia|constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia|constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  prop_apply_p (Hfullshape ( &( "current" ) ) cu1).
  Intros_p HcuShape.
  destruct HcuShape as [Hculen Hcurows].
  assert (Hequal : equal = n0) by lia.
  subst equal.
  pose proof PreH8 as Hmasks.
  rewrite Z.shiftl_1_l in Hmasks.
  pose proof PreH22 as [Hnxlen _].
  assert (Hcopy : game_distribution n0 width cu1).
  { eapply (game_distribution_copy__cf_streak_loop n0 width nx1 cu1);
      [exact PreH22|exact Hculen|exact Hcurows| |].
    - intros e a He Ha.
      specialize (PreH23 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)) in PreH23.
      exact PreH23.
    - intros e a He Ha.
      specialize (PreH24 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)),
        (game_Znth_default__cf_streak_loop _ nx1 e inhabitant (@nil Z) ltac:(lia)) in PreH24.
      exact PreH24. }
  assert (Htotal : total = game_count n0 width mod 1000000007).
  { rewrite PreH27. apply game_distribution_total__cf_streak_loop; [lia|lia|exact PreH22]. }
  rewrite (game_count_rem_mod__cf_streak_loop n0 (width - 1)) in PreH16.
  rewrite (game_rem_mod_nonneg__cf_streak_loop (answer * 3) 1000000007 ltac:(nia) ltac:(lia)) in PreH2.
  assert (Hstreak : game_streak n0 width (streak + 1)).
  { apply game_streak_step__cf_streak_loop; [exact PreH17|].
    rewrite <- Htotal, <- PreH16. exact PreH2. }
  replace (width + 1 - 1) with width by lia.
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  rewrite (game_count_rem_mod__cf_streak_loop n0 width).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_22_3 : count_fillings_entail_wit_22_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia|constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia|constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  prop_apply_p (Hfullshape ( &( "current" ) ) cu1).
  Intros_p HcuShape.
  destruct HcuShape as [Hculen Hcurows].
  assert (Hequal : equal = m0) by lia.
  subst equal.
  pose proof PreH8 as Hmasks.
  rewrite Z.shiftl_1_l in Hmasks.
  pose proof PreH22 as [Hnxlen _].
  assert (Hcopy : game_distribution m0 width cu1).
  { eapply (game_distribution_copy__cf_streak_loop m0 width nx1 cu1);
      [exact PreH22|exact Hculen|exact Hcurows| |].
    - intros e a He Ha.
      specialize (PreH23 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)) in PreH23.
      exact PreH23.
    - intros e a He Ha.
      specialize (PreH24 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)),
        (game_Znth_default__cf_streak_loop _ nx1 e inhabitant (@nil Z) ltac:(lia)) in PreH24.
      exact PreH24. }
  assert (Htotal : total = game_count m0 width mod 1000000007).
  { rewrite PreH27. apply game_distribution_total__cf_streak_loop; [lia|lia|exact PreH22]. }
  assert (Hstreak : game_streak m0 width 0).
  { apply game_streak_zero__cf_streak_loop. lia. }
  replace (width + 1 - 1) with width by lia.
  Right.
  Exists de1 em1 ee1 cu1 nx1.
  rewrite (game_count_rem_mod__cf_streak_loop m0 width).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_22_4 : count_fillings_entail_wit_22_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia|constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia|constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  prop_apply_p (Hfullshape ( &( "current" ) ) cu1).
  Intros_p HcuShape.
  destruct HcuShape as [Hculen Hcurows].
  assert (Hequal : equal = n0) by lia.
  subst equal.
  pose proof PreH8 as Hmasks.
  rewrite Z.shiftl_1_l in Hmasks.
  pose proof PreH22 as [Hnxlen _].
  assert (Hcopy : game_distribution n0 width cu1).
  { eapply (game_distribution_copy__cf_streak_loop n0 width nx1 cu1);
      [exact PreH22|exact Hculen|exact Hcurows| |].
    - intros e a He Ha.
      specialize (PreH23 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)) in PreH23.
      exact PreH23.
    - intros e a He Ha.
      specialize (PreH24 e a ltac:(lia)).
      rewrite (game_Znth_default__cf_streak_loop _ cu1 e inhabitant (@nil Z) ltac:(lia)),
        (game_Znth_default__cf_streak_loop _ nx1 e inhabitant (@nil Z) ltac:(lia)) in PreH24.
      exact PreH24. }
  assert (Htotal : total = game_count n0 width mod 1000000007).
  { rewrite PreH27. apply game_distribution_total__cf_streak_loop; [lia|lia|exact PreH22]. }
  assert (Hstreak : game_streak n0 width 0).
  { apply game_streak_zero__cf_streak_loop. lia. }
  replace (width + 1 - 1) with width by lia.
  Left.
  Exists de1 em1 ee1 cu1 nx1.
  rewrite (game_count_rem_mod__cf_streak_loop n0 width).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_count_fillings_return_wit_1_split_goal_1 : count_fillings_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold game_spec.
  replace (width - 1) with m0 in PreH14 by lia.
  assert (Hc : 0 <= game_count n0 m0) by apply game_count_nonneg__cf_ordinary_results.
  rewrite Z.rem_mod_nonneg in PreH14 by lia.
  exact PreH14.
Qed.

Lemma proof_of_count_fillings_return_wit_1 : count_fillings_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_fillings_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_fillings_return_wit_2_split_goal_1 : count_fillings_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold game_spec.
  replace (width - 1) with n0 in PreH14 by lia.
  assert (Hc : 0 <= game_count m0 n0) by apply game_count_nonneg__cf_ordinary_results.
  rewrite Z.rem_mod_nonneg in PreH14 by lia.
  rewrite (game_count_transpose__cf_ordinary_results n0 m0 ltac:(lia) ltac:(lia)).
  exact PreH14.
Qed.

Lemma proof_of_count_fillings_return_wit_2 : count_fillings_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_fillings_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_fillings_return_wit_3_split_goal_1 : count_fillings_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hequal : equal = m0) by lia.
  assert (Htotal : total = game_count m0 width mod 1000000007).
  { rewrite PreH30, Hequal. apply game_distribution_total__cf_early_return; [lia|lia|exact PreH25]. }
  assert (Hmasks : masks = 2 ^ m0).
  { rewrite PreH11, Z.shiftl_mul_pow2 by lia. ring. }
  assert (Hstates : states = m0 * 2 ^ m0).
  { rewrite PreH14, Hmasks. reflexivity. }
  assert (Hcurrent : total = (answer * 3) mod 1000000007).
  { rewrite PreH5. apply game_rem_mod__cf_early_return. nia. }
  rewrite (game_count_rem_mod__cf_early_return m0 (width - 1)) in PreH19.
  assert (Hfull : game_streak m0 width (streak + 1)).
  { apply game_streak_step__cf_outer_step; [exact PreH20|].
    rewrite <- Htotal, <- PreH19. exact Hcurrent. }
  replace (streak + 1) with (m0 * 2 ^ m0) in Hfull by lia.
  assert (Hvalue : (total * retval) mod 1000000007 = game_count m0 n0 mod 1000000007).
  { apply (game_early_return_value__cf_early_return m0 n0 width total retval);
      [lia|lia|exact Hfull|exact Htotal|exact PreH1]. }
  unfold game_spec. rewrite <- PreH5.
  rewrite game_rem_mod__cf_early_return by nia.
  rewrite signed_last_nbits_eq.
  - rewrite (game_count_transpose__cf_early_return n0 m0 ltac:(lia) ltac:(lia)).
    exact Hvalue.
  - lia.
  - change (-2147483648 <= (total * retval) mod 1000000007 < 2147483648).
    pose proof (Z.mod_pos_bound (total * retval) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_count_fillings_return_wit_3 : count_fillings_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_fillings_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_count_fillings_return_wit_4_split_goal_1 : count_fillings_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hequal : equal = n0) by lia.
  assert (Htotal : total = game_count n0 width mod 1000000007).
  { rewrite PreH30, Hequal. apply game_distribution_total__cf_early_return; [lia|lia|exact PreH25]. }
  assert (Hmasks : masks = 2 ^ n0).
  { rewrite PreH11, Z.shiftl_mul_pow2 by lia. ring. }
  assert (Hstates : states = n0 * 2 ^ n0).
  { rewrite PreH14, Hmasks. reflexivity. }
  assert (Hcurrent : total = (answer * 3) mod 1000000007).
  { rewrite PreH5. apply game_rem_mod__cf_early_return. nia. }
  rewrite (game_count_rem_mod__cf_early_return n0 (width - 1)) in PreH19.
  assert (Hfull : game_streak n0 width (streak + 1)).
  { apply game_streak_step__cf_outer_step; [exact PreH20|].
    rewrite <- Htotal, <- PreH19. exact Hcurrent. }
  replace (streak + 1) with (n0 * 2 ^ n0) in Hfull by lia.
  assert (Hvalue : (total * retval) mod 1000000007 = game_count n0 m0 mod 1000000007).
  { apply (game_early_return_value__cf_early_return n0 m0 width total retval);
      [lia|lia|exact Hfull|exact Htotal|exact PreH1]. }
  unfold game_spec. rewrite <- PreH5.
  rewrite game_rem_mod__cf_early_return by nia.
  rewrite signed_last_nbits_eq.
  -
    exact Hvalue.
  - lia.
  - change (-2147483648 <= (total * retval) mod 1000000007 < 2147483648).
    pose proof (Z.mod_pos_bound (total * retval) 1000000007 ltac:(lia)). lia.
Qed.

Lemma proof_of_count_fillings_return_wit_4 : count_fillings_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_fillings_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_count_fillings_return_wit_5_split_goal_1 : count_fillings_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH6, <- PreH7. unfold game_spec.
  rewrite PreH4, PreH1. unfold game_power.
  rewrite (proj1 (game_count_one_dimensional__cf_ordinary_results n PreH8)).
  reflexivity.
Qed.

Lemma proof_of_count_fillings_return_wit_5 : count_fillings_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_fillings_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_count_fillings_return_wit_6_split_goal_1 : count_fillings_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH6, <- PreH7. unfold game_spec.
  rewrite PreH4, PreH1. unfold game_power.
  rewrite (proj2 (game_count_one_dimensional__cf_ordinary_results m PreH10)).
  reflexivity.
Qed.

Lemma proof_of_count_fillings_return_wit_6 : count_fillings_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_fillings_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_1 : count_fillings_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength ( &( "degree" ) ) 8 256 de).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.

Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_2 : count_fillings_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with |- ?P |-- _ =>
    change (P |-- ALL r : Z, ALL _ : 0 <= r < 8,
      “ Zlength (Znth r de inhabitant) = 256 ”)
  end.
  Intros_r r Hr.
  prop_apply_p (IntArray2.full_Zlength ( &( "degree" ) ) 8 256 de).
  Intros_p Hlen.
  rewrite (Znth_indep de r inhabitant nil) by lia.
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i ( &( "degree" ) ) r 8 256 de ltac:(lia)).
  prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr ( &( "degree" ) ) 256 r) 256 (Znth r de nil)).
  Intros_p Hrow. dump_pre_spatial. exact Hrow.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_3 : count_fillings_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_mask" ) ) 8 256 256 em).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.

Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_4 : count_fillings_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with |- ?P |-- _ =>
    change (P |-- ALL p : Z, ALL _ : 0 <= p < 8,
      “ Zlength (Znth p em inhabitant) = 256 /\
        forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p em inhabitant) inhabitant) = 256 ”)
  end.
  Intros_r p Hp.
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_mask" ) ) 8 256 256 em).
  Intros_p Hlen.
  rewrite (Znth_indep em p inhabitant nil) by lia.
  sep_apply_l_atomic (IntArray3.full_split_to_missing_i ( &( "edge_mask" ) ) p 8 256 256 em ltac:(lia)).
  prop_apply_p (IntArray3.PlaneArray.full_Zlength (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 p) 256 256 (Znth p em nil)).
  Intros_p Hplane.
  lazymatch goal with
  | |- ?P |-- _ => change (P |-- “ Zlength (Znth p em nil) = 256 ” &&
    “ forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p em nil) inhabitant) = 256 ”)
  end.
  split_pures.
  - dump_pre_spatial. exact Hplane.
  - lazymatch goal with |- ?P |-- _ =>
      change (P |-- ALL r : Z, ALL _ : 0 <= r < 256,
        “ Zlength (Znth r (Znth p em nil) inhabitant) = 256 ”)
    end.
    Intros_r r Hr.
    rewrite (Znth_indep (Znth p em nil) r inhabitant nil) by lia.
    sep_apply_l_atomic (IntArray3.PlaneArray.full_split_to_missing_i (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 p) r 256 256 (Znth p em nil) ltac:(lia)).
    prop_apply_p (IntArray3.PlaneArray.ElemArray.full_Zlength (IntArray3.PlaneArray.row_addr (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 p) 256 r) 256 (Znth r (Znth p em nil) nil)).
    Intros_p Hrow. dump_pre_spatial. exact Hrow.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_5 : count_fillings_partial_solve_wit_3_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_equal" ) ) 8 256 256 ee).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.

Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_6 : count_fillings_partial_solve_wit_3_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with |- ?P |-- _ =>
    change (P |-- ALL p : Z, ALL _ : 0 <= p < 8,
      “ Zlength (Znth p ee inhabitant) = 256 /\
        forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p ee inhabitant) inhabitant) = 256 ”)
  end.
  Intros_r p Hp.
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_equal" ) ) 8 256 256 ee).
  Intros_p Hlen.
  rewrite (Znth_indep ee p inhabitant nil) by lia.
  sep_apply_l_atomic (IntArray3.full_split_to_missing_i ( &( "edge_equal" ) ) p 8 256 256 ee ltac:(lia)).
  prop_apply_p (IntArray3.PlaneArray.full_Zlength (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 p) 256 256 (Znth p ee nil)).
  Intros_p Hplane.
  lazymatch goal with
  | |- ?P |-- _ => change (P |-- “ Zlength (Znth p ee nil) = 256 ” &&
    “ forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p ee nil) inhabitant) = 256 ”)
  end.
  split_pures.
  - dump_pre_spatial. exact Hplane.
  - lazymatch goal with |- ?P |-- _ =>
      change (P |-- ALL r : Z, ALL _ : 0 <= r < 256,
        “ Zlength (Znth r (Znth p ee nil) inhabitant) = 256 ”)
    end.
    Intros_r r Hr.
    rewrite (Znth_indep (Znth p ee nil) r inhabitant nil) by lia.
    sep_apply_l_atomic (IntArray3.PlaneArray.full_split_to_missing_i (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 p) r 256 256 (Znth p ee nil) ltac:(lia)).
    prop_apply_p (IntArray3.PlaneArray.ElemArray.full_Zlength (IntArray3.PlaneArray.row_addr (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 p) 256 r) 256 (Znth r (Znth p ee nil) nil)).
    Intros_p Hrow. dump_pre_spatial. exact Hrow.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_3_pure : count_fillings_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_4.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_5.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_3_pure_split_goal_6.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_1 : count_fillings_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength ( &( "degree" ) ) 8 256 de).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.

Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_2 : count_fillings_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with |- ?P |-- _ =>
    change (P |-- ALL r : Z, ALL _ : 0 <= r < 8,
      “ Zlength (Znth r de inhabitant) = 256 ”)
  end.
  Intros_r r Hr.
  prop_apply_p (IntArray2.full_Zlength ( &( "degree" ) ) 8 256 de).
  Intros_p Hlen.
  rewrite (Znth_indep de r inhabitant nil) by lia.
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i ( &( "degree" ) ) r 8 256 de ltac:(lia)).
  prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr ( &( "degree" ) ) 256 r) 256 (Znth r de nil)).
  Intros_p Hrow. dump_pre_spatial. exact Hrow.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_3 : count_fillings_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_mask" ) ) 8 256 256 em).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.

Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_4 : count_fillings_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with |- ?P |-- _ =>
    change (P |-- ALL p : Z, ALL _ : 0 <= p < 8,
      “ Zlength (Znth p em inhabitant) = 256 /\
        forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p em inhabitant) inhabitant) = 256 ”)
  end.
  Intros_r p Hp.
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_mask" ) ) 8 256 256 em).
  Intros_p Hlen.
  rewrite (Znth_indep em p inhabitant nil) by lia.
  sep_apply_l_atomic (IntArray3.full_split_to_missing_i ( &( "edge_mask" ) ) p 8 256 256 em ltac:(lia)).
  prop_apply_p (IntArray3.PlaneArray.full_Zlength (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 p) 256 256 (Znth p em nil)).
  Intros_p Hplane.
  lazymatch goal with
  | |- ?P |-- _ => change (P |-- “ Zlength (Znth p em nil) = 256 ” &&
    “ forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p em nil) inhabitant) = 256 ”)
  end.
  split_pures.
  - dump_pre_spatial. exact Hplane.
  - lazymatch goal with |- ?P |-- _ =>
      change (P |-- ALL r : Z, ALL _ : 0 <= r < 256,
        “ Zlength (Znth r (Znth p em nil) inhabitant) = 256 ”)
    end.
    Intros_r r Hr.
    rewrite (Znth_indep (Znth p em nil) r inhabitant nil) by lia.
    sep_apply_l_atomic (IntArray3.PlaneArray.full_split_to_missing_i (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 p) r 256 256 (Znth p em nil) ltac:(lia)).
    prop_apply_p (IntArray3.PlaneArray.ElemArray.full_Zlength (IntArray3.PlaneArray.row_addr (IntArray3.plane_addr ( &( "edge_mask" ) ) 256 256 p) 256 r) 256 (Znth r (Znth p em nil) nil)).
    Intros_p Hrow. dump_pre_spatial. exact Hrow.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_5 : count_fillings_partial_solve_wit_4_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_equal" ) ) 8 256 256 ee).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.

Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_6 : count_fillings_partial_solve_wit_4_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with |- ?P |-- _ =>
    change (P |-- ALL p : Z, ALL _ : 0 <= p < 8,
      “ Zlength (Znth p ee inhabitant) = 256 /\
        forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p ee inhabitant) inhabitant) = 256 ”)
  end.
  Intros_r p Hp.
  prop_apply_p (IntArray3.full_Zlength ( &( "edge_equal" ) ) 8 256 256 ee).
  Intros_p Hlen.
  rewrite (Znth_indep ee p inhabitant nil) by lia.
  sep_apply_l_atomic (IntArray3.full_split_to_missing_i ( &( "edge_equal" ) ) p 8 256 256 ee ltac:(lia)).
  prop_apply_p (IntArray3.PlaneArray.full_Zlength (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 p) 256 256 (Znth p ee nil)).
  Intros_p Hplane.
  lazymatch goal with
  | |- ?P |-- _ => change (P |-- “ Zlength (Znth p ee nil) = 256 ” &&
    “ forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p ee nil) inhabitant) = 256 ”)
  end.
  split_pures.
  - dump_pre_spatial. exact Hplane.
  - lazymatch goal with |- ?P |-- _ =>
      change (P |-- ALL r : Z, ALL _ : 0 <= r < 256,
        “ Zlength (Znth r (Znth p ee nil) inhabitant) = 256 ”)
    end.
    Intros_r r Hr.
    rewrite (Znth_indep (Znth p ee nil) r inhabitant nil) by lia.
    sep_apply_l_atomic (IntArray3.PlaneArray.full_split_to_missing_i (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 p) r 256 256 (Znth p ee nil) ltac:(lia)).
    prop_apply_p (IntArray3.PlaneArray.ElemArray.full_Zlength (IntArray3.PlaneArray.row_addr (IntArray3.plane_addr ( &( "edge_equal" ) ) 256 256 p) 256 r) 256 (Znth r (Znth p ee nil) nil)).
    Intros_p Hrow. dump_pre_spatial. exact Hrow.
Qed.

Lemma proof_of_count_fillings_partial_solve_wit_4_pure : count_fillings_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_4.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_5.
  - Goal_apply proof_of_count_fillings_partial_solve_wit_4_pure_split_goal_6.
Qed.

Lemma proof_of_build_transitions_entail_wit_7_split_goal_1 : build_transitions_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec r row) as [Heq | Hneq].
  - subst r. exact PreH1.
  - apply PreH22. lia.
Qed.

Lemma proof_of_build_transitions_entail_wit_7 : build_transitions_entail_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_transitions_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_count_fillings_entail_wit_3_1 : count_fillings_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  set (updated := replace_Znth clear_equal (replace_Znth clear_mask 0 (Znth clear_equal cu1 inhabitant)) cu1).
  prop_apply_p (Hfullshape ( &( "current" ) ) updated).
  Intros_p Hupdated. destruct Hupdated as [Hulen Hurows].
  assert (Hrowlen : Zlength (Znth clear_equal updated inhabitant) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256)
      updated inhabitant clear_equal Hurows). lia. }
  unfold updated in Hulen, Hrowlen.
  rewrite Zlength_replace_Znth in Hulen.
  rewrite Znth_replace_Znth_Same in Hrowlen by lia.
  rewrite Zlength_replace_Znth in Hrowlen.
  Left.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros r c Hrc. unfold updated.
    destruct (Z.eq_dec r clear_equal) as [Heq | Hneq].
    + subst r. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c clear_mask) as [Heq | Hneq].
      * subst c. rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_3_2 : count_fillings_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  set (updated := replace_Znth clear_equal (replace_Znth clear_mask 0 (Znth clear_equal cu1 inhabitant)) cu1).
  prop_apply_p (Hfullshape ( &( "current" ) ) updated).
  Intros_p Hupdated. destruct Hupdated as [Hulen Hurows].
  assert (Hrowlen : Zlength (Znth clear_equal updated inhabitant) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256)
      updated inhabitant clear_equal Hurows). lia. }
  unfold updated in Hulen, Hrowlen.
  rewrite Zlength_replace_Znth in Hulen.
  rewrite Znth_replace_Znth_Same in Hrowlen by lia.
  rewrite Zlength_replace_Znth in Hrowlen.
  Right.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros r c Hrc. unfold updated.
    destruct (Z.eq_dec r clear_equal) as [Heq | Hneq].
    + subst r. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c clear_mask) as [Heq | Hneq].
      * subst c. rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_6_1 : count_fillings_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  set (updated := replace_Znth (n0 - 1) (replace_Znth mask 1 (Znth (n0 - 1) cu1 inhabitant)) cu1).
  prop_apply_p (Hfullshape ( &( "current" ) ) updated).
  Intros_p Hupdated. destruct Hupdated as [Hulen Hurows].
  assert (Hrowlen : Zlength (Znth (n0 - 1) updated inhabitant) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256)
      updated inhabitant (n0 - 1) Hurows). lia. }
  unfold updated in Hulen, Hrowlen.
  rewrite Zlength_replace_Znth in Hulen.
  rewrite Znth_replace_Znth_Same in Hrowlen by lia.
  rewrite Zlength_replace_Znth in Hrowlen.
  Left.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros r c Hrc. unfold updated.
    destruct (Z.eq_dec r (n0 - 1)) as [Heq | Hneq].
    + subst r. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c mask) as [Heq | Hneq].
      * subst c. rewrite Znth_replace_Znth_Same by lia.
        split; intros; [reflexivity | lia].
      * rewrite Znth_replace_Znth_Diff by lia.
        destruct (PreH12 (n0 - 1) c ltac:(lia)) as [Hone Hzero].
        split; intros; [apply Hone | apply Hzero]; lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH12 r c ltac:(lia)) as [Hone Hzero].
      split; intros; [lia | apply Hzero; lia].
Qed.

Lemma proof_of_count_fillings_entail_wit_6_2 : count_fillings_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  set (updated := replace_Znth (m0 - 1) (replace_Znth mask 1 (Znth (m0 - 1) cu1 inhabitant)) cu1).
  prop_apply_p (Hfullshape ( &( "current" ) ) updated).
  Intros_p Hupdated. destruct Hupdated as [Hulen Hurows].
  assert (Hrowlen : Zlength (Znth (m0 - 1) updated inhabitant) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256)
      updated inhabitant (m0 - 1) Hurows). lia. }
  unfold updated in Hulen, Hrowlen.
  rewrite Zlength_replace_Znth in Hulen.
  rewrite Znth_replace_Znth_Same in Hrowlen by lia.
  rewrite Zlength_replace_Znth in Hrowlen.
  Right.
  Exists de1 em1 ee1 updated nx1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros r c Hrc. unfold updated.
    destruct (Z.eq_dec r (m0 - 1)) as [Heq | Hneq].
    + subst r. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c mask) as [Heq | Hneq].
      * subst c. rewrite Znth_replace_Znth_Same by lia.
        split; intros; [reflexivity | lia].
      * rewrite Znth_replace_Znth_Diff by lia.
        destruct (PreH12 (m0 - 1) c ltac:(lia)) as [Hone Hzero].
        split; intros; [apply Hone | apply Hzero]; lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (PreH12 r c ltac:(lia)) as [Hone Hzero].
      split; intros; [lia | apply Hzero; lia].
Qed.

Lemma proof_of_count_fillings_entail_wit_10_1 : count_fillings_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  set (updated := replace_Znth clear_equal (replace_Znth clear_mask 0 (Znth clear_equal nx1 inhabitant)) nx1).
  prop_apply_p (Hfullshape ( &( "next_count" ) ) updated).
  Intros_p Hupdated. destruct Hupdated as [Hulen Hurows].
  assert (Hrowlen : Zlength (Znth clear_equal updated inhabitant) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256)
      updated inhabitant clear_equal Hurows). lia. }
  unfold updated in Hulen, Hrowlen.
  rewrite Zlength_replace_Znth in Hulen.
  rewrite Znth_replace_Znth_Same in Hrowlen by lia.
  rewrite Zlength_replace_Znth in Hrowlen.
  Left.
  Exists de1 em1 ee1 cu1 updated.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros r c Hrc. unfold updated.
    destruct (Z.eq_dec r clear_equal) as [Heq | Hneq].
    + subst r. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c clear_mask) as [Heq | Hneq].
      * subst c. rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia.
Qed.

Lemma proof_of_count_fillings_entail_wit_10_2 : count_fillings_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi rows,
    indexed_seg (IntArray2.row_at x 256) lo hi rows |--
    “ Zlength rows = hi - lo /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x lo hi rows. revert lo.
    induction rows as [|row rows IH]; intros lo.
    - cbn [indexed_seg]. Intros_p Hlo.
      dump_pre_spatial. split; [rewrite Zlength_nil; lia | constructor].
    - cbn [indexed_seg]. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x 256 lo) 256 row).
      Intros_p Hrow.
      prop_apply_p (IH (lo + 1)). Intros_p Htail.
      dump_pre_spatial. destruct Htail as [Hlen Hrows].
      split; [rewrite Zlength_cons; lia | constructor; assumption]. }
  assert (Hfullshape : forall x rows, IntArray2.full x 8 256 rows |--
    “ Zlength rows = 8 /\ Forall (fun row => Zlength row = 256) rows ”).
  { intros x rows. exact (Hshape x 0 8 rows). }
  set (updated := replace_Znth clear_equal (replace_Znth clear_mask 0 (Znth clear_equal nx1 inhabitant)) nx1).
  prop_apply_p (Hfullshape ( &( "next_count" ) ) updated).
  Intros_p Hupdated. destruct Hupdated as [Hulen Hurows].
  assert (Hrowlen : Zlength (Znth clear_equal updated inhabitant) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256)
      updated inhabitant clear_equal Hurows). lia. }
  unfold updated in Hulen, Hrowlen.
  rewrite Zlength_replace_Znth in Hulen.
  rewrite Znth_replace_Znth_Same in Hrowlen by lia.
  rewrite Zlength_replace_Znth in Hrowlen.
  Right.
  Exists de1 em1 ee1 cu1 updated.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros r c Hrc. unfold updated.
    destruct (Z.eq_dec r clear_equal) as [Heq | Hneq].
    + subst r. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c clear_mask) as [Heq | Hneq].
      * subst c. rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia.
Qed.
