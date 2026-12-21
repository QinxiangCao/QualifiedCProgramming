From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import eval_c_program.
#[local] Existing Instance eval_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import eval_goal.
From SimpleC.EE.QCP_demos_human Require Import eval_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.eval_lib.
Local Open Scope sac.

Lemma proof_of_eval_safety_wit_13_split_goal_1 : eval_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_13_split_goal_2 : eval_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_13 : eval_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_safety_wit_13_split_goal_1 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_safety_wit_13_split_goal_2 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_safety_wit_15_split_goal_1 : eval_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_15_split_goal_2 : eval_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_15 : eval_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_safety_wit_15_split_goal_1 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_safety_wit_15_split_goal_2 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_safety_wit_17_split_goal_1 : eval_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_17_split_goal_2 : eval_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_17 : eval_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_safety_wit_17_split_goal_1 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_safety_wit_17_split_goal_2 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_safety_wit_19_split_goal_1 : eval_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_19_split_goal_2 : eval_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_19 : eval_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_safety_wit_19_split_goal_1 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_safety_wit_19_split_goal_2 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_safety_wit_21_split_goal_1 : eval_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_21_split_goal_2 : eval_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try lia;
    match goal with
    | H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst
    end;
    cbn [bin_safe_cond] in *;
    dump_pre_spatial; tauto.
Qed.

Lemma proof_of_eval_safety_wit_21 : eval_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_eval_safety_wit_21_split_goal_1 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
  - Goal_apply (proof_of_eval_safety_wit_21_split_goal_2 e0 l e var_value e_t e1 e2 op v v_2 v_3 retval retval_2).
Qed.

Lemma proof_of_eval_safety_wit_28_split_goal_1 : eval_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct op; simpl in *; exfalso; lia.
Qed.

Lemma proof_of_eval_safety_wit_28 : eval_safety_wit_28.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_safety_wit_28_split_goal_1.
Qed.

Lemma proof_of_eval_safety_wit_31_split_goal_1 : eval_safety_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [UnOpID] in *; try contradiction.
  match goal with H : safe_eval (EUnop _ _) _ |- _ => inversion H; subst end.
  assumption.
Qed.

Lemma proof_of_eval_safety_wit_31 : eval_safety_wit_31.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_safety_wit_31_split_goal_1.
Qed.

Lemma proof_of_eval_safety_wit_32_split_goal_1 : eval_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0; unfold store_expr_aux.
  - Intros_p Htag. exfalso. lia.
  - Intros_p Htag. exfalso. lia.
  - Intros p. exfalso. lia.
  - Intros p1 p2. exfalso. lia.
Qed.

Lemma proof_of_eval_safety_wit_32 : eval_safety_wit_32.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_safety_wit_32_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_1_split_goal_1 : eval_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [UnOpID expr_eval] in *; congruence.
Qed.

Lemma proof_of_eval_return_wit_1_split_goal_spatial : eval_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  try match goal with H : 1 = UnOpID _ |- _ => rewrite <- H end.
  Exists v_2.
  repeat match goal with
  | |- ?P ** _ |-- _ => cancel P
  | |- ?P |-- _ => cancel P
  end; try reflexivity.
Qed.

Lemma proof_of_eval_return_wit_1 : eval_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_2_split_goal_1 : eval_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [UnOpID expr_eval] in *; try discriminate.
  destruct (Z.eqb (expr_eval e1 l) 0) eqn:Heq; auto.
  apply Z.eqb_eq in Heq. contradiction.
Qed.

Lemma proof_of_eval_return_wit_2_split_goal_spatial : eval_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  try match goal with H : 1 = UnOpID _ |- _ => rewrite <- H end.
  Exists v_2.
  repeat match goal with
  | |- ?P ** _ |-- _ => cancel P
  | |- ?P |-- _ => cancel P
  end; try reflexivity.
Qed.

Lemma proof_of_eval_return_wit_2 : eval_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_eval_return_wit_3_split_goal_1 : eval_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  destruct op; cbn [UnOpID expr_eval] in *; try discriminate.
  assert (expr_eval e1 l = 0) as Heq by lia.
  rewrite Heq. reflexivity.
Qed.

Lemma proof_of_eval_return_wit_3_split_goal_spatial : eval_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  cbn [store_expr].
  try match goal with H : 1 = UnOpID _ |- _ => rewrite <- H end.
  Exists v_2.
  repeat match goal with
  | |- ?P ** _ |-- _ => cancel P
  | |- ?P |-- _ => cancel P
  end; try reflexivity.
Qed.

Lemma proof_of_eval_return_wit_3 : eval_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_3_split_goal_1.
Qed.
