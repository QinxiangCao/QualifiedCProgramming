From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Data_structures.stack Require Import stack_goal.
From SimpleC.EE.LLM_bench.Data_structures.stack Require Import stack_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.stack.stack_lib.
Local Open Scope sac.

Lemma proof_of_push_return_wit_1_split_goal_spatial : push_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_stack.
  Intros concrete.
  Exists (concrete ++ x :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_single stack n x).
    sep_apply_l_atomic (IntArray.full_to_seg stack n concrete).
    sep_apply_l_atomic (IntArray.seg_merge_to_full stack 0 n (n+1) concrete (x :: nil) ltac:(lia)).
    replace (stack + 0 * sizeof(INT)) with stack by lia.
    replace (n + 1 - 0) with (n+1) by lia.
    cancel.
  - dump_pre_spatial.
    apply stack_representation_push__push_state; assumption.
Qed.

Lemma proof_of_push_return_wit_1 : push_return_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_push_return_wit_1_split_goal_spatial. Qed.

Lemma proof_of_pop_entail_wit_1 : pop_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_stack.
  Intros concrete.
  Exists concrete.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_pop_return_wit_1_split_goal_1 : pop_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (stack_representation_pop__pop_state top rest concrete n PreH1 PreH3) as Hpop.
  tauto.
Qed.

Lemma proof_of_pop_return_wit_1_split_goal_spatial : pop_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stack_representation_pop__pop_state top rest concrete n PreH1 PreH3) as (Hconcrete & Hlen & Hrep & Htop).
  sep_apply_l_atomic (IntArray.full_split_to_seg stack (n-1) n concrete ltac:(lia)).
  sep_apply_l_atomic (IntArray.seg_to_undef_seg stack (n-1) n (sublist (n-1) n concrete)).
  sep_apply_l_atomic (IntArray.seg_to_full stack 0 (n-1) (sublist 0 (n-1) concrete)).
  replace (stack + 0 * sizeof(INT)) with stack by lia.
  replace (n - 1 - 0) with (n-1) by lia.
  unfold store_stack.
  Exists (sublist 0 (n-1) concrete).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite Hconcrete.
    replace (n-1) with (Zlength (rev rest)) by lia.
    rewrite sublist_app_exact1.
    rewrite Hlen. exact Hrep.
Qed.

Lemma proof_of_pop_return_wit_1 : pop_return_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_pop_return_wit_1_split_goal_spatial. Goal_apply proof_of_pop_return_wit_1_split_goal_1. Qed.

Lemma proof_of_build_entail_wit_1 : build_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength stack n input).
  Intros_p Hlen.
  destruct (Z.eq_dec n 0) as [Hz | Hpos].
  - Left. split_pure_spatial; [cancel | split_pures; dump_pre_spatial; lia].
  - Right. Exists (sll_from_array (sublist 0 1 input)).
    split_pure_spatial.
    + sep_apply (IntArray.full_split_to_seg stack 1 n input ltac:(lia)).
      sep_apply (IntArray.seg_to_full stack 0 1 (sublist 0 1 input)).
      replace (stack + 0 * sizeof(INT)) with stack by lia.
      replace (1 - 0) with 1 by lia.
      unfold store_stack. Exists (sublist 0 1 input).
      split_pure_spatial; [cancel |].
      dump_pre_spatial.
      apply stack_representation_prefix__build_loop; lia.
    + split_pures; dump_pre_spatial; try lia.
      unfold BuildStackPrefix. reflexivity.
Qed.

Lemma proof_of_build_entail_wit_2 : build_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists prefix.
  split_pure_spatial.
  - sep_apply (IntArray.seg_split_to_seg stack i (i+1) n (sublist i n input) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg stack i (i+1) (sublist 0 (i+1-i) (sublist i n input))).
    rewrite Zsublist_Zsublist by lia.
    replace (i + 1 - i + i) with (i+1) by lia.
    replace (n - i + i) with n by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Znth_sublist by lia.
    f_equal. lia.
Qed.



Lemma proof_of_build_entail_wit_3 : build_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (sll_cons x prefix).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    apply build_stack_prefix_succ__build_loop; auto; lia.
Qed.

Lemma proof_of_build_return_wit_1_split_goal_spatial : build_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength stack n input).
  Intros_p Hlength.
  unfold store_stack.
  Exists input.
  split_pure_spatial.
  - cancel (IntArray.full stack n input).
  - dump_pre_spatial.
    unfold stack_representation, sll_from_array.
    split.
    + rewrite Zlength_correct, length_rev, <- Zlength_correct.
      exact Hlength.
    + rewrite rev_involutive. reflexivity.
Qed.

Lemma proof_of_build_return_wit_1 : build_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_build_return_wit_2_split_goal_spatial : build_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (build_stack_prefix_complete__build_completion prefix input i n
    ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as [Hi Hprefix].
  subst i prefix.
  rewrite Zsublist_nil by lia.
  rewrite IntArray.seg_empty.
  Intros_p Heq.
  cancel (store_stack stack (sll_from_array input) n).
Qed.

Lemma proof_of_build_return_wit_2 : build_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_return_wit_2_split_goal_spatial.
Qed.

