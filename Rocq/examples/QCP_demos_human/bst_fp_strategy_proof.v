From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_c_program.
#[local] Existing Instance bst_fp_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_c_program.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma bst_fp_strategy0_correctness : bst_fp_strategy0.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; cancel.
Qed.

Lemma bst_fp_strategy1_correctness : bst_fp_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; aggressive_pre_process.
  all: dump_pre_spatial; auto.
Qed.

Lemma bst_fp_strategy2_correctness : bst_fp_strategy2.
  LLM_pre_process ltac:(lia || int_auto).
  cancel.
  Intros_r tr0.
  Intros_r tr1.
  Intros_r v.
  Intros_r tr2.
  Intros_r k.
  Intros_r l.
  Intros_r r.
  cancel.
  apply_sepcon_adjoint.
  Intros.
  subst.
  simpl.
  cancel.
  Exists l r.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right
  ].
  split_pure_spatial.
  - cancel (store_tree r p tr2).
    cancel (store_tree l p tr1).
    cancel ((p + 8)%Z # Ptr |-> fa).
    cancel ((p + 16)%Z # Ptr |-> r).
    cancel ((p + 12)%Z # Ptr |-> l).
    cancel ((p + 4)%Z # Int |-> v).
    cancel ((p + 0)%Z # Int |-> k).
  - split_pures.
    + dump_pre_spatial.
      unfold NULL in *.
      auto.
    + dump_pre_spatial.
    unfold NULL in *.
      lia.
Qed.
