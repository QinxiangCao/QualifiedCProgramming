From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import eval_c_program.
#[local] Existing Instance eval_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import eval_goal.
From SimpleC.EE.QCP_demos_LLM Require Import eval_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.eval_lib.
Local Open Scope sac.

Lemma proof_of_eval_safety_wit_13_split_goal_1 : eval_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_13_split_goal_2 : eval_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_13 : eval_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_eval_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_eval_safety_wit_15_split_goal_1 : eval_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_15_split_goal_2 : eval_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_15 : eval_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_eval_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_eval_safety_wit_17_split_goal_1 : eval_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_17_split_goal_2 : eval_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_17 : eval_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_eval_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_eval_safety_wit_19_split_goal_1 : eval_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_19_split_goal_2 : eval_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_19 : eval_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_eval_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_eval_safety_wit_21_split_goal_1 : eval_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_21_split_goal_2 : eval_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [BinOpID] in *; try discriminate; try contradiction.
  dump_pre_spatial.
  match goal with H : safe_eval (EBinop _ _ _) _ |- _ => inversion H; subst end.
  cbn [bin_safe_cond] in *.
  tauto.
Qed.

Lemma proof_of_eval_safety_wit_21 : eval_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_eval_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_eval_safety_wit_28_split_goal_1 : eval_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct op; cbn [BinOpID] in *; dump_pre_spatial; lia.
Qed.

Lemma proof_of_eval_safety_wit_28 : eval_safety_wit_28.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_safety_wit_28_split_goal_1.
Qed.

Lemma proof_of_eval_safety_wit_31_split_goal_1 : eval_safety_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  destruct op; cbn [UnOpID] in *; try contradiction.
  dump_pre_spatial.
  exact (safe_eval_un_cond T_uminus e1 l PreH3).
Qed.

Lemma proof_of_eval_safety_wit_31 : eval_safety_wit_31.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_safety_wit_31_split_goal_1.
Qed.

Lemma proof_of_eval_safety_wit_32_split_goal_1 : eval_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0; cbn [store_expr_aux].
  - Intros_p Htag. dump_pre_spatial. lia.
  - Intros_p Htag. dump_pre_spatial. lia.
  - Intros p. dump_pre_spatial. lia.
  - Intros p1 p2. dump_pre_spatial. lia.
Qed.

Lemma proof_of_eval_safety_wit_32 : eval_safety_wit_32.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_eval_safety_wit_32_split_goal_1.
Qed.

Lemma proof_of_eval_entail_wit_1 : eval_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0 as [n|n|op a|op a b]; cbn [store_expr].
  - Exists 0. cbn [store_expr_aux].
    LLM_pre_process ltac:(lia || int_auto || auto).
  - Exists 1. cbn [store_expr_aux].
    LLM_pre_process ltac:(lia || int_auto || auto).
  - Intros p. Exists 3. cbn [store_expr_aux]. Exists p.
    LLM_pre_process ltac:(lia || int_auto || auto).
  - Intros p q. Exists 2. cbn [store_expr_aux]. Exists p q.
    LLM_pre_process ltac:(lia || int_auto || auto).
Qed.

Lemma proof_of_eval_entail_wit_2 : eval_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros_p Htag. subst e_t. Exists n 0.
    LLM_pre_process ltac:(lia || int_auto || auto).
  - Intros_p Htag. exfalso. lia.
  - Intros p. exfalso. lia.
  - Intros p q. exfalso. lia.
Qed.

Lemma proof_of_eval_entail_wit_3 : eval_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros_p Htag. exfalso. lia.
  - Intros_p Htag. subst e_t.
    prop_apply_p (IntArray.full_Zlength var_value 100 l).
    Intros_p Hlen.
    match goal with Hsafe : safe_eval (EVar n) l |- _ => inversion Hsafe; subst end.
    Exists n 1.
    split_pure_spatial.
    + simpl eval_addr_expr. cancel.
    + split_pures; dump_pre_spatial; try assumption; try reflexivity; rewrite Zlength_correct in Hlen; lia.
  - Intros p. exfalso. lia.
  - Intros p q. exfalso. lia.
Qed.

Lemma proof_of_eval_entail_wit_4 : eval_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros_p Htag. exfalso. lia.
  - Intros_p Htag. exfalso. lia.
  - Intros p. exfalso. lia.
  - Intros p q. subst e_t.
    Exists a b op 2 (BinOpID op) p q.
    LLM_pre_process ltac:(lia || int_auto || auto).
Qed.

Lemma proof_of_eval_entail_wit_5 : eval_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct e0 as [n|n|op a|op a b]; cbn [store_expr_aux].
  - Intros_p Htag. exfalso. lia.
  - Intros_p Htag. exfalso. lia.
  - Intros p. subst e_t.
    Exists op a 3 (UnOpID op) p.
    LLM_pre_process ltac:(lia || int_auto || auto).
  - Intros p q. exfalso. lia.
Qed.

Lemma proof_of_eval_return_wit_1_split_goal_1 : eval_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst. destruct op; cbn [UnOpID expr_eval] in *; try contradiction; reflexivity.
Qed.

Lemma proof_of_eval_return_wit_1_split_goal_spatial : eval_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t. rewrite PreH10. cbn [store_expr]. Exists v_2.
  cancel (store_expr v_2 e1).
  simpl eval_addr_expr. cancel.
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
  subst. destruct op; cbn [UnOpID expr_eval] in *; try discriminate.
  destruct (Z.eqb_spec (expr_eval e1 l) 0); lia.
Qed.

Lemma proof_of_eval_return_wit_2_split_goal_spatial : eval_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t. rewrite PreH11. cbn [store_expr]. Exists v_2.
  cancel (store_expr v_2 e1).
  simpl eval_addr_expr. cancel.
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
  subst. destruct op; cbn [UnOpID expr_eval] in *; try discriminate.
  destruct (Z.eqb_spec (expr_eval e1 l) 0); lia.
Qed.

Lemma proof_of_eval_return_wit_3_split_goal_spatial : eval_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e0 e_t. rewrite PreH11. cbn [store_expr]. Exists v_2.
  cancel (store_expr v_2 e1).
  simpl eval_addr_expr. cancel.
Qed.

Lemma proof_of_eval_return_wit_3 : eval_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_eval_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_eval_return_wit_3_split_goal_1.
Qed.
