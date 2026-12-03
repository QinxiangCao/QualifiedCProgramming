From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import eval_goal.
From SimpleC.EE.QCP_demos_human Require Import eval_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.eval_lib.
Local Open Scope sac.

Require Import SimpleC.EE.QCP_demos_human.eval_proof_manual1.

Lemma proof_of_eval_return_wit_4_split_goal_1 : eval_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  dump_pre_spatial.
  cbn [expr_eval].
  destruct (Z.eqb (expr_eval e1 l) (expr_eval e2 l)) eqn:Heq;
    [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]; lia.
Qed.

Lemma proof_of_eval_return_wit_4_split_goal_spatial : eval_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
  cbn [BinOpID].
  cancel.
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
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  dump_pre_spatial.
  cbn [expr_eval].
  destruct (Z.eqb (expr_eval e1 l) (expr_eval e2 l)) eqn:Heq;
    [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]; lia.
Qed.

Lemma proof_of_eval_return_wit_5_split_goal_spatial : eval_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
  cbn [BinOpID].
  cancel.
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
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  dump_pre_spatial.
  cbn [expr_eval].
  destruct (Z.eqb (expr_eval e1 l) (expr_eval e2 l)) eqn:Heq;
    [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]; lia.
Qed.

Lemma proof_of_eval_return_wit_6_split_goal_spatial : eval_return_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
  cbn [BinOpID].
  cancel.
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
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  dump_pre_spatial.
  cbn [expr_eval].
  destruct (Z.eqb (expr_eval e1 l) (expr_eval e2 l)) eqn:Heq;
    [apply Z.eqb_eq in Heq | apply Z.eqb_neq in Heq]; lia.
Qed.

Lemma proof_of_eval_return_wit_7_split_goal_spatial : eval_return_wit_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
  destruct op; cbn [BinOpID] in *; try lia.
  cbn [store_expr].
  Exists v_2 v_3.
  cancel (store_expr v_3 e2).
  cancel (store_expr v_2 e1).
  cancel ((&((e) # "expr" ->ₛ "t")) # Int |-> 2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr |-> v_2).
  cancel ((&((e) # "expr" ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr |-> v_3).
  cbn [BinOpID].
  cancel.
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
  - Goal_apply proof_of_eval_return_wit_8_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_8_split_goal_1.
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
  - Goal_apply proof_of_eval_return_wit_9_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_9_split_goal_1.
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
  - Goal_apply proof_of_eval_return_wit_10_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_10_split_goal_1.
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
  - Goal_apply proof_of_eval_return_wit_11_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_11_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_12_split_goal_1 : eval_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct op; cbn [BinOpID] in *; try lia;
  subst; cbn [expr_eval].
  all: repeat match goal with
  | |- context [Z.gtb ?a ?b] => destruct (Z.gtb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_12_split_goal_spatial : eval_return_wit_12_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply (proof_of_eval_return_wit_12_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_12_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_13_split_goal_1 : eval_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct op; cbn [BinOpID] in *; try lia;
  subst; cbn [expr_eval].
  all: repeat match goal with
  | |- context [Z.gtb ?a ?b] => destruct (Z.gtb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_13_split_goal_spatial : eval_return_wit_13_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply (proof_of_eval_return_wit_13_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_13_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_14_split_goal_1 : eval_return_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct op; cbn [BinOpID] in *; try lia;
  subst; cbn [expr_eval].
  all: repeat match goal with
  | |- context [Z.gtb ?a ?b] => destruct (Z.gtb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_14_split_goal_spatial : eval_return_wit_14_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply (proof_of_eval_return_wit_14_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_14_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_15_split_goal_1 : eval_return_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct op; cbn [BinOpID] in *; try lia;
  subst; cbn [expr_eval].
  all: repeat match goal with
  | |- context [Z.gtb ?a ?b] => destruct (Z.gtb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  end; lia.
Qed.

Lemma proof_of_eval_return_wit_15_split_goal_spatial : eval_return_wit_15_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply (proof_of_eval_return_wit_15_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_15_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_16_split_goal_1 : eval_return_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; simpl in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_16_split_goal_spatial : eval_return_wit_16_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply proof_of_eval_return_wit_16_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_16_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_17_split_goal_1 : eval_return_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; simpl in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_17_split_goal_spatial : eval_return_wit_17_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply proof_of_eval_return_wit_17_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_17_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_18_split_goal_1 : eval_return_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; simpl in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_18_split_goal_spatial : eval_return_wit_18_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply proof_of_eval_return_wit_18_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_18_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_19_split_goal_1 : eval_return_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; simpl in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_19_split_goal_spatial : eval_return_wit_19_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply proof_of_eval_return_wit_19_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_19_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_20_split_goal_1 : eval_return_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; simpl in *; try lia; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_20_split_goal_spatial : eval_return_wit_20_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 v.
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
  - Goal_apply proof_of_eval_return_wit_20_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_20_split_goal_1.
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
  subst e0.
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
  - Goal_apply (proof_of_eval_return_wit_21_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_21_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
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
  subst e0.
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
  - Goal_apply (proof_of_eval_return_wit_22_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_22_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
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
  subst e0.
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
  - Goal_apply (proof_of_eval_return_wit_23_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval).
  - Goal_apply (proof_of_eval_return_wit_23_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval).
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
  subst e0.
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
  - Goal_apply (proof_of_eval_return_wit_24_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval).
  - Goal_apply (proof_of_eval_return_wit_24_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval).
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
  subst e0.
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
  - Goal_apply (proof_of_eval_return_wit_25_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_25_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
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
  subst e0.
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
  - Goal_apply (proof_of_eval_return_wit_26_split_goal_spatial e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_return_wit_26_split_goal_1 e0 l e e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_return_wit_27_split_goal_1 : eval_return_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; cbn [expr_eval]; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_27_split_goal_spatial : eval_return_wit_27_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; cbn [store_expr]; cancel.
Qed.

Lemma proof_of_eval_return_wit_27 : eval_return_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_27_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_27_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_28_split_goal_1 : eval_return_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; cbn [expr_eval]; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_28_split_goal_spatial : eval_return_wit_28_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; cbn [store_expr]; cancel.
Qed.

Lemma proof_of_eval_return_wit_28 : eval_return_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_28_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_28_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_6_pure_split_goal_1 : eval_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with
  | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst; assumption
  end.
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
  subst.
  match goal with
  | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst; assumption
  end.
Qed.

Lemma proof_of_eval_partial_solve_wit_7_pure : eval_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_7_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_8_pure_split_goal_1 : eval_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with
  | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst; assumption
  end.
Qed.

Lemma proof_of_eval_partial_solve_wit_8_pure : eval_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_8_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_9_pure_split_goal_1 : eval_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with
  | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst; assumption
  end.
Qed.

Lemma proof_of_eval_partial_solve_wit_9_pure : eval_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_9_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_10_pure_split_goal_1 : eval_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with
  | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst; assumption
  end.
Qed.

Lemma proof_of_eval_partial_solve_wit_10_pure : eval_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_10_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_11_pure_split_goal_1 : eval_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with
  | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst; assumption
  end.
Qed.

Lemma proof_of_eval_partial_solve_wit_11_pure : eval_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_partial_solve_wit_11_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_13_pure_split_goal_1 : eval_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with H : safe_eval (EUnop _ _) _ |- _ => inversion H; subst end.
  assumption.
Qed.

Lemma proof_of_eval_partial_solve_wit_13_pure : eval_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_partial_solve_wit_13_pure_split_goal_1.
Qed.

Lemma proof_of_eval_partial_solve_wit_14_pure_split_goal_1 : eval_partial_solve_wit_14_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  match goal with H : safe_eval (EUnop _ _) _ |- _ => inversion H; subst end.
  assumption.
Qed.

Lemma proof_of_eval_partial_solve_wit_14_pure : eval_partial_solve_wit_14_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_partial_solve_wit_14_pure_split_goal_1.
Qed.

Lemma proof_of_eval_which_implies_wit_1 : eval_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0 as [n|n|op a|op a b]; cbn [store_expr store_expr_aux].
  - Exists 0. split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
  - Exists 1. split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
  - Intros p. Exists 3 p. split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
  - Intros p q. Exists 2 p q. split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_eval_which_implies_wit_2 : eval_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e_t. destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros. Exists n. split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
  - Intros. exfalso; lia.
  - Intros p. exfalso; lia.
  - Intros p q. exfalso; lia.
Qed.

Lemma proof_of_eval_which_implies_wit_3 : eval_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e_t. destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros. exfalso; lia.
  - Intros.
    prop_apply_p (IntArray.full_Zlength var_value 100 l).
    Intros.
    match goal with H : safe_eval (EVar n) l |- _ => inversion H; subst end.
    Exists n. split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; try reflexivity; rewrite Zlength_correct in *; lia].
  - Intros p. exfalso; lia.
  - Intros p q. exfalso; lia.
Qed.

Lemma proof_of_eval_which_implies_wit_4 : eval_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e_t. destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros. exfalso; lia.
  - Intros. exfalso; lia.
  - Intros p. exfalso; lia.
  - Intros p q. Exists a b op (BinOpID op) p q.
    split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_eval_which_implies_wit_5 : eval_which_implies_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e_t. destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros. exfalso; lia.
  - Intros. exfalso; lia.
  - Intros p. Exists op a (UnOpID op) p.
    split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
  - Intros p q. exfalso; lia.
Qed.
