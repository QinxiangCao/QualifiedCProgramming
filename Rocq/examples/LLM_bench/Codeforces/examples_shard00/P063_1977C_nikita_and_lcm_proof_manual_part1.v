From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.
Local Open Scope sac.

Lemma proof_of_gcdll_entail_wit_2_split_goal_1 : gcdll_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in *.
  transitivity (Z.gcd a_2 b_2).
  - apply gcd_mod_step_nonnegative__gcd_arithmetic; lia.
  - exact PreH5.
Qed.

Lemma proof_of_gcdll_entail_wit_2_split_goal_2 : gcdll_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos a_2 b_2 ltac:(lia) ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_gcdll_entail_wit_2_split_goal_3 : gcdll_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos a_2 b_2 ltac:(lia) ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gcdll_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_gcdll_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_gcdll_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_gcdll_return_wit_1_split_goal_1 : gcdll_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst b_2.
  unfold GcdValue in *.
  rewrite Z.gcd_0_r in PreH5.
  rewrite Z.abs_eq in PreH5 by lia.
  exact PreH5.
Qed.

Lemma proof_of_gcdll_return_wit_1 : gcdll_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gcdll_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_lcm_cap_safety_wit_5_split_goal_1 : lcm_cap_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH8.
  subst g.
  destruct (gcd_positive_bounds__lcm_cap_contract a b PreH4 PreH6)
    as [Hg_pos [Hg_le_b Hg_div_a]].
  assert (Hg_le_a : Z.gcd a b <= a).
  { apply Z.divide_pos_le; [lia | exact Hg_div_a]. }
  assert (Hquot_pos : 0 < a ÷ Z.gcd a b).
  { rewrite Z.quot_div_exact; [apply Z.div_str_pos; lia | lia | exact Hg_div_a]. }
  assert (Hmul :
    (a ÷ Z.gcd a b) * b <=
    (cap ÷ b) * b).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  pose proof (Z.mul_quot_le cap b ltac:(lia) ltac:(lia)) as Hfloor.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_lcm_cap_safety_wit_5_split_goal_2 : lcm_cap_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH8.
  subst g.
  destruct (gcd_positive_bounds__lcm_cap_contract a b PreH4 PreH6)
    as [Hg_pos [Hg_le_b Hg_div_a]].
  assert (Hg_le_a : Z.gcd a b <= a).
  { apply Z.divide_pos_le; [lia | exact Hg_div_a]. }
  assert (Hquot_pos : 0 < a ÷ Z.gcd a b).
  { rewrite Z.quot_div_exact; [apply Z.div_str_pos; lia | lia | exact Hg_div_a]. }
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_lcm_cap_safety_wit_5 : lcm_cap_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lcm_cap_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_lcm_cap_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_lcm_cap_entail_wit_1_split_goal_1 : lcm_cap_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH1.
  subst retval.
  destruct (gcd_positive_bounds__lcm_cap_contract a b PreH4 PreH6)
    as [Hg_pos [Hg_le_b Hg_div_a]].
  exact Hg_le_b.
Qed.

Lemma proof_of_lcm_cap_entail_wit_1_split_goal_2 : lcm_cap_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH1.
  subst retval.
  destruct (gcd_positive_bounds__lcm_cap_contract a b PreH4 PreH6)
    as [Hg_pos [Hg_le_b Hg_div_a]].
  exact Hg_pos.
Qed.

Lemma proof_of_lcm_cap_entail_wit_1 : lcm_cap_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lcm_cap_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_lcm_cap_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_lcm_cap_return_wit_1_split_goal_1 : lcm_cap_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH9.
  subst g.
  unfold LcmCapValue.
  rewrite (lcm_as_gcd_quotient_product__lcm_cap_contract a b PreH5 PreH7).
  destruct (Z.leb ((a ÷ Z.gcd a b) * b) cap) eqn:Hle.
  - apply Z.leb_le in Hle. lia.
  - reflexivity.
Qed.

Lemma proof_of_lcm_cap_return_wit_1 : lcm_cap_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lcm_cap_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_lcm_cap_return_wit_2_split_goal_1 : lcm_cap_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH9.
  subst g.
  unfold LcmCapValue.
  rewrite (lcm_as_gcd_quotient_product__lcm_cap_contract a b PreH5 PreH7).
  destruct (Z.leb ((a ÷ Z.gcd a b) * b) cap) eqn:Hle.
  - reflexivity.
  - apply Z.leb_gt in Hle. lia.
Qed.

Lemma proof_of_lcm_cap_return_wit_2_split_goal_2 : lcm_cap_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH9.
  subst g.
  destruct (gcd_positive_bounds__lcm_cap_contract a b PreH5 PreH7)
    as [Hg_pos [Hg_le_b Hg_div_a]].
  assert (Hg_le_a : Z.gcd a b <= a).
  { apply Z.divide_pos_le; [lia | exact Hg_div_a]. }
  assert (Hquot_pos : 0 < a ÷ Z.gcd a b).
  { rewrite Z.quot_div_exact; [apply Z.div_str_pos; lia | lia | exact Hg_div_a]. }
  nia.
Qed.

Lemma proof_of_lcm_cap_return_wit_2 : lcm_cap_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lcm_cap_return_wit_2_split_goal_1.
  - Goal_apply proof_of_lcm_cap_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_lcm_cap_return_wit_3_split_goal_1 : lcm_cap_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GcdValue in PreH8.
  subst g.
  unfold LcmCapValue.
  rewrite (lcm_as_gcd_quotient_product__lcm_cap_contract a b PreH4 PreH6).
  pose proof (Z.mul_succ_quot_gt cap b ltac:(lia) ltac:(lia)) as Hnext.
  assert (Hproduct : cap < (a ÷ Z.gcd a b) * b) by nia.
  destruct (Z.leb ((a ÷ Z.gcd a b) * b) cap) eqn:Hle.
  - apply Z.leb_le in Hle. lia.
  - reflexivity.
Qed.

Lemma proof_of_lcm_cap_return_wit_3 : lcm_cap_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lcm_cap_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_cmp_int_return_wit_1_split_goal_1 : cmp_int_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompareResult.
  right; right; split; lia.
Qed.

Lemma proof_of_cmp_int_return_wit_1 : cmp_int_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_int_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cmp_int_return_wit_2_split_goal_1 : cmp_int_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompareResult.
  right; left; split; lia.
Qed.

Lemma proof_of_cmp_int_return_wit_2 : cmp_int_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_int_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_cmp_int_return_wit_3_split_goal_1 : cmp_int_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompareResult.
  left; split; lia.
Qed.

Lemma proof_of_cmp_int_return_wit_3 : cmp_int_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_int_return_wit_3_split_goal_1.
Qed.


Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original.
  unfold CopyMaxState, sublist.
  simpl.
  tauto.
Qed.



Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_1 : solver_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original.
  assert (Hcopied_len : Zlength copied = i).
  { unfold CopyMaxState in PreH12.
    destruct PreH12 as [Hcopied _].
    rewrite Hcopied.
    rewrite Zlength_sublist by lia.
    lia. }
  assert (Hlast :
    Znth (i - 0) (copied ++ (Znth i input_values 0 :: nil)) 0 =
      Znth i input_values 0).
  { rewrite Z.sub_0_r.
    rewrite app_Znth2 by lia.
    rewrite Hcopied_len, Z.sub_diag.
    reflexivity. }
  rewrite Hlast.
  apply (copy_max_state_step_high__copy_loop input_values copied i mx);
    try assumption; lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_2 : solver_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original.
  assert (Hcopied_len : Zlength copied = i).
  { unfold CopyMaxState in PreH12.
    destruct PreH12 as [Hcopied _].
    rewrite Hcopied.
    rewrite Zlength_sublist by lia.
    lia. }
  rewrite Z.sub_0_r.
  rewrite app_Znth2 by lia.
  rewrite Hcopied_len, Z.sub_diag.
  rewrite Znth0_cons.
  specialize (PreH7 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_1 : solver_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original.
  assert (Hcopied_len : Zlength copied = i).
  { unfold CopyMaxState in PreH12.
    destruct PreH12 as [Hcopied _].
    rewrite Hcopied.
    rewrite Zlength_sublist by lia.
    lia. }
  assert (Hlast :
    Znth (i - 0) (copied ++ (Znth i input_values 0 :: nil)) 0 =
      Znth i input_values 0).
  { rewrite Z.sub_0_r.
    rewrite app_Znth2 by lia.
    rewrite Hcopied_len, Z.sub_diag.
    reflexivity. }
  rewrite Hlast in PreH1.
  apply copy_max_state_step_low__copy_loop; try assumption.
  - lia.
  - specialize (PreH7 i ltac:(lia)).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfinished : finished_i = n) by lia.
  destruct (copy_max_state_complete__copy_exit
    original copied finished_i mx ltac:(lia) ltac:(lia) PreH11
    ltac:(intros pos_idx Hpos; apply PreH6; lia)) as (_ & _ & _ & Hmx).
  unfold LcmPrefixState.
  exists 1.
  split.
  - apply least_common_empty_is_one__copy_exit.
  - assert (Htest : Z.leb 1 mx = true) by (apply Z.leb_le; lia).
    rewrite Htest.
    reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfinished : finished_i = n) by lia.
  subst finished_i.
  subst original.
  exact PreH11.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (copy_max_state_complete__copy_exit
    original copied finished_i mx ltac:(lia) ltac:(lia) PreH11
    ltac:(intros pos_idx Hpos; apply PreH6; lia)) as (_ & _ & _ & Hmx).
  exact Hmx.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_4 : solver_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (copy_max_state_complete__copy_exit
    original copied finished_i mx ltac:(lia) ltac:(lia) PreH11
    ltac:(intros pos_idx Hpos; apply PreH6; lia)) as (_ & _ & Hcopied_bounds & _).
  apply Hcopied_bounds.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_5 : solver_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (copy_max_state_complete__copy_exit
    original copied finished_i mx ltac:(lia) ltac:(lia) PreH11
    ltac:(intros pos_idx Hpos; apply PreH6; lia)) as (_ & Hcopied_length & _).
  lia.
Qed.











Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply least_common_prefix_extend__lcm_prefix; eauto.
  apply PreH11. lia.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  subst original.
  eapply (full_lcm_outside_array_spec__lcm_prefix
            input_values copied n mx_2 all); eassumption.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  exact PreH17.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  subst all.
  exact PreH19.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_2 : solver_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply permutation_preserves_pointwise_bounds__lcm_prefix; eauto.
Qed.





Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(first [assumption | congruence | lia |
    (assert (i = n) by lia; subst i all; assumption) |
    (eapply permutation_preserves_pointwise_bounds__lcm_prefix; eauto)]).
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original.
  apply divisor_best_initial__divisor_init.
Qed.





Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(first [assumption |
    apply divisor_best_initial__divisor_init | lia]).
Qed.





Lemma proof_of_solver_entail_wit_10_split_goal_1 : solver_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst mx_2.
  assert (Hz : z = 0 \/ z = 1) by lia.
  destruct Hz as [-> | ->].
  - rewrite Znth0_cons.
    apply divisor_scan_initial__divisor_init. lia.
  - rewrite Znth_cons by lia.
    rewrite Znth0_cons.
    apply divisor_scan_initial__divisor_init.
    destruct (two_divisors_bounds__divisor_init mx_4 q_2 PreH11 PreH13 PreH14)
      as [_ [Hlow _]].
    exact Hlow.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_2 : solver_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst mx_2.
  assert (Hz : z = 0 \/ z = 1) by lia.
  destruct Hz as [-> | ->].
  - rewrite Znth0_cons. lia.
  - rewrite Znth_cons by lia.
    rewrite Znth0_cons.
    destruct (two_divisors_bounds__divisor_init mx_4 q_2 PreH11 PreH13 PreH14)
      as [_ [Hlow _]].
    lia.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_3 : solver_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst mx_2.
  assert (Hz : z = 0 \/ z = 1) by lia.
  destruct Hz as [-> | ->].
  - rewrite Znth0_cons.
    destruct (two_divisors_bounds__divisor_init mx_4 q_2 PreH11 PreH13 PreH14)
      as [[_ Hhigh] _].
    exact Hhigh.
  - rewrite Znth_cons by lia.
    rewrite Znth0_cons.
    destruct (two_divisors_bounds__divisor_init mx_4 q_2 PreH11 PreH13 PreH14)
      as [_ [_ Hhigh]].
    exact Hhigh.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_4 : solver_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst mx_2.
  assert (Hz : z = 0 \/ z = 1) by lia.
  destruct Hz as [-> | ->].
  - rewrite Znth0_cons. exact PreH11.
  - rewrite Znth_cons by lia.
    rewrite Znth0_cons.
    destruct (two_divisors_bounds__divisor_init mx_4 q_2 PreH11 PreH13 PreH14)
      as [_ [Hlow _]].
    exact Hlow.
Qed.











Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [eapply (proof_of_solver_entail_wit_10_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2); first [eassumption | reflexivity | lia]]) |
    (solve [eapply (proof_of_solver_entail_wit_10_split_goal_2 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2); first [eassumption | reflexivity | lia]]) |
    (solve [eapply (proof_of_solver_entail_wit_10_split_goal_3 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2); first [eassumption | reflexivity | lia]]) |
    (solve [eapply (proof_of_solver_entail_wit_10_split_goal_4 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma verified_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrange : forall k : Z, 0 <= k < n ->
    1 <= Znth k input_values 0 <= 1000000000).
  { intros k Hk. apply PreH3. lia. }
  Exists input_values.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; lia.
Qed.
