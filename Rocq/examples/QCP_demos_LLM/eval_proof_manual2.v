From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import eval_goal.
From SimpleC.EE.QCP_demos_LLM Require Import eval_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.eval_lib.
Local Open Scope sac.

Require Import SimpleC.EE.QCP_demos_LLM.eval_proof_manual1.

Lemma proof_of_eval_return_wit_4_split_goal_1 : eval_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  destruct (Z.eqb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_4_split_goal_spatial : eval_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  cbn [store_expr BinOpID].
  Exists v_2 v_3.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_eval_return_wit_4 : eval_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_4_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_5_split_goal_1 : eval_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  destruct (Z.eqb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_5_split_goal_spatial : eval_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  cbn [store_expr BinOpID].
  Exists v_2 v_3.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_eval_return_wit_5 : eval_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_5_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_6_split_goal_1 : eval_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  destruct (Z.eqb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_6_split_goal_spatial : eval_return_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  cbn [store_expr BinOpID].
  Exists v_2 v_3.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_eval_return_wit_6 : eval_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_6_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_7_split_goal_1 : eval_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  destruct (Z.eqb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_7_split_goal_spatial : eval_return_wit_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  cbn [store_expr BinOpID].
  Exists v_2 v_3.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_eval_return_wit_7 : eval_return_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_7_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_8_split_goal_1 : eval_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  dump_pre_spatial.
  cbn [expr_eval].
  rewrite Z.geb_leb.
  destruct (Z.leb_spec (expr_eval e2 l) (expr_eval e1 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_8_split_goal_spatial : eval_return_wit_8_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_8 : eval_return_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_8_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_8_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_9_split_goal_1 : eval_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  dump_pre_spatial.
  cbn [expr_eval].
  rewrite Z.geb_leb.
  destruct (Z.leb_spec (expr_eval e2 l) (expr_eval e1 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_9_split_goal_spatial : eval_return_wit_9_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_9 : eval_return_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_9_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_9_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_10_split_goal_1 : eval_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  dump_pre_spatial.
  cbn [expr_eval].
  destruct (Z.leb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_10_split_goal_spatial : eval_return_wit_10_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_10 : eval_return_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_10_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_10_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_11_split_goal_1 : eval_return_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try congruence.
  dump_pre_spatial.
  cbn [expr_eval].
  destruct (Z.leb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_11_split_goal_spatial : eval_return_wit_11_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_11 : eval_return_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_11_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_11_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_12_split_goal_1 : eval_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (op = T_gt) by (destruct op; cbn [BinOpID] in *; try reflexivity; lia).
  subst.
  cbn [expr_eval].
  destruct (Z.gtb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_12_split_goal_spatial : eval_return_wit_12_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH13.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_12 : eval_return_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_12_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_12_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_13_split_goal_1 : eval_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (op = T_gt) by (destruct op; cbn [BinOpID] in *; try reflexivity; lia).
  subst.
  cbn [expr_eval].
  destruct (Z.gtb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_13_split_goal_spatial : eval_return_wit_13_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH13.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_13 : eval_return_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_13_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_13_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_14_split_goal_1 : eval_return_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (op = T_lt) by (destruct op; cbn [BinOpID] in *; try reflexivity; lia).
  subst.
  cbn [expr_eval].
  destruct (Z.ltb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_14_split_goal_spatial : eval_return_wit_14_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH13.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_14 : eval_return_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_14_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_14_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_15_split_goal_1 : eval_return_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (op = T_lt) by (destruct op; cbn [BinOpID] in *; try reflexivity; lia).
  subst.
  cbn [expr_eval].
  destruct (Z.ltb_spec (expr_eval e1 l) (expr_eval e2 l)); lia.
Qed.

Lemma proof_of_eval_return_wit_15_split_goal_spatial : eval_return_wit_15_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH13.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_15 : eval_return_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_15_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_15_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_16_split_goal_1 : eval_return_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_16_split_goal_spatial : eval_return_wit_16_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH12.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_16 : eval_return_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_16_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_16_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_17_split_goal_1 : eval_return_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_17_split_goal_spatial : eval_return_wit_17_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH12.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_17 : eval_return_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_17_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_17_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_18_split_goal_1 : eval_return_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_18_split_goal_spatial : eval_return_wit_18_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH12.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_18 : eval_return_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_18_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_18_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_19_split_goal_1 : eval_return_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_19_split_goal_spatial : eval_return_wit_19_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH12.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_19 : eval_return_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_19_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_19_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_20_split_goal_1 : eval_return_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_20_split_goal_spatial : eval_return_wit_20_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  rewrite PreH12.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int |-> BinOpID op).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
Qed.

Lemma proof_of_eval_return_wit_20 : eval_return_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_20_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_20_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_21_split_goal_1 : eval_return_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => let Heq := fresh "Heq" in destruct (Z.eqb x y) eqn:Heq; [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_21_split_goal_spatial : eval_return_wit_21_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  match goal with H : v = BinOpID op |- _ => rewrite H end.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_2 e1).
  cancel (store_expr v_3 e2).
  cancel.
Qed.

Lemma proof_of_eval_return_wit_21 : eval_return_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_21_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_21_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_22_split_goal_1 : eval_return_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => let Heq := fresh "Heq" in destruct (Z.eqb x y) eqn:Heq; [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_22_split_goal_spatial : eval_return_wit_22_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  match goal with H : v = BinOpID op |- _ => rewrite H end.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_2 e1).
  cancel (store_expr v_3 e2).
  cancel.
Qed.

Lemma proof_of_eval_return_wit_22 : eval_return_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_22_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_22_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_23_split_goal_1 : eval_return_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => let Heq := fresh "Heq" in destruct (Z.eqb x y) eqn:Heq; [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_23_split_goal_spatial : eval_return_wit_23_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  match goal with H : v = BinOpID op |- _ => rewrite H end.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_2 e1).
  cancel (store_expr v_3 e2).
  cancel.
Qed.

Lemma proof_of_eval_return_wit_23 : eval_return_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_23_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval).
  - Goal_apply (proof_of_eval_return_wit_23_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval).
Qed.

Lemma proof_of_eval_return_wit_24_split_goal_1 : eval_return_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => let Heq := fresh "Heq" in destruct (Z.eqb x y) eqn:Heq; [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_24_split_goal_spatial : eval_return_wit_24_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  match goal with H : v = BinOpID op |- _ => rewrite H end.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_2 e1).
  cancel (store_expr v_3 e2).
  cancel.
Qed.

Lemma proof_of_eval_return_wit_24 : eval_return_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_24_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval).
  - Goal_apply (proof_of_eval_return_wit_24_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval).
Qed.

Lemma proof_of_eval_return_wit_25_split_goal_1 : eval_return_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => let Heq := fresh "Heq" in destruct (Z.eqb x y) eqn:Heq; [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_25_split_goal_spatial : eval_return_wit_25_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  match goal with H : v = BinOpID op |- _ => rewrite H end.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_2 e1).
  cancel (store_expr v_3 e2).
  cancel.
Qed.

Lemma proof_of_eval_return_wit_25 : eval_return_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_25_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_25_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_26_split_goal_1 : eval_return_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [expr_eval].
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => let Heq := fresh "Heq" in destruct (Z.eqb x y) eqn:Heq; [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_26_split_goal_spatial : eval_return_wit_26_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t.
  match goal with H : v = BinOpID op |- _ => rewrite H end.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_2 e1).
  cancel (store_expr v_3 e2).
  cancel.
Qed.

Lemma proof_of_eval_return_wit_26 : eval_return_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_26_split_goal_spatial e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_26_split_goal_1 e0 l e e1 e2 op e_t v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_27_split_goal_1 : eval_return_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_eval_return_wit_27_split_goal_spatial : eval_return_wit_27_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. cbn [store_expr].
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 1).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int |-> n).
Qed.

Lemma proof_of_eval_return_wit_27 : eval_return_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_27_split_goal_spatial e0 l e n e_t).
  - Goal_apply (proof_of_eval_return_wit_27_split_goal_1 e0 l e n e_t).
Qed.

Lemma proof_of_eval_return_wit_28_split_goal_1 : eval_return_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_eval_return_wit_28_split_goal_spatial : eval_return_wit_28_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. cbn [store_expr].
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 0).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int |-> n).
Qed.

Lemma proof_of_eval_return_wit_28 : eval_return_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_return_wit_28_split_goal_spatial e0 l e n e_t).
  - Goal_apply (proof_of_eval_return_wit_28_split_goal_1 e0 l e n e_t).
Qed.

Lemma proof_of_eval_partial_solve_wit_2_pure_split_goal_1 : eval_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst e0.
  eapply safe_eval_bin_left; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_2_pure : eval_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_3_pure_split_goal_1 : eval_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst e0.
  eapply safe_eval_bin_right; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_3_pure : eval_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_4_pure_split_goal_1 : eval_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst e0.
  eapply safe_eval_bin_left; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_4_pure : eval_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_5_pure_split_goal_1 : eval_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst e0.
  eapply safe_eval_bin_right; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_5_pure : eval_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_6_pure_split_goal_1 : eval_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst e0.
  eapply safe_eval_bin_left; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_6_pure : eval_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_6_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_7_pure_split_goal_1 : eval_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst e0.
  eapply safe_eval_bin_right; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_7_pure : eval_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_7_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_8_pure_split_goal_1 : eval_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. subst. eapply safe_eval_un_arg; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_8_pure : eval_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_eval_partial_solve_wit_8_pure_split_goal_1 e0 l e var_value op e1 e_t v v_2).
Qed.

Lemma proof_of_eval_partial_solve_wit_9_pure_split_goal_1 : eval_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. subst. eapply safe_eval_un_arg; eauto.
Qed.

Lemma proof_of_eval_partial_solve_wit_9_pure : eval_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_eval_partial_solve_wit_9_pure_split_goal_1 e0 l e var_value op e1 e_t v v_2).
Qed.
