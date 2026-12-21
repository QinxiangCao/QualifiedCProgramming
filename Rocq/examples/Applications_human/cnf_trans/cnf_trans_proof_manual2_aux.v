From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.cnf_trans Require Import cnf_trans_c_program cnf_trans_goal.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.cnf_trans Require Import smt_lang_lib.
From SimpleC.EE.Applications_human.cnf_trans Require Import cnf_trans_lib.
From SimpleC.EE.Applications_human Require Import malloc.
From SimpleC.EE.Applications_human Require Import super_poly_sll2.
Local Open Scope sac.

Opaque Z.add Z.sub Z.mul Z.opp Z.of_nat Z.of_N Z.succ.

(* Already exported by cnf_trans_proof_auto.v.
Lemma proof_of_prop2cnf_partial_solve_wit_2_pure : prop2cnf_partial_solve_wit_2_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.
*)

(* Already exported by cnf_trans_proof_auto.v.
Lemma proof_of_prop2cnf_partial_solve_wit_20_pure : prop2cnf_partial_solve_wit_20_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.
*)

Lemma proof_of_prop2cnf_partial_solve_wit_19_pure_split_goal_1 :
  prop2cnf_partial_solve_wit_19_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold make_predata, make_prop2cnf_ret in PreH21.
  assert (Hpcnt : pcnt'_1 <= pcnt'_2).
  { eapply pcnt_upper_incr; exact PreH21. }
  lia.
Qed.

Lemma proof_of_prop2cnf_partial_solve_wit_19_pure_split_goal_2 :
  prop2cnf_partial_solve_wit_19_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold make_predata, make_prop2cnf_ret in PreH21.
  assert (Hpcnt : pcnt'_1 <= pcnt'_2).
  { eapply pcnt_upper_incr; exact PreH21. }
  lia.
Qed.

Lemma proof_of_prop2cnf_partial_solve_wit_19_pure : prop2cnf_partial_solve_wit_19_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_partial_solve_wit_19_pure_split_goal_1.
  Goal_apply proof_of_prop2cnf_partial_solve_wit_19_pure_split_goal_2.
Qed.

(* Already exported by cnf_trans_proof_auto.v.
Lemma proof_of_prop2cnf_partial_solve_wit_34_pure : prop2cnf_partial_solve_wit_34_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.
*)

Lemma proof_of_prop2cnf_which_implies_wit_1 : prop2cnf_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply store_SmtProp_unfold.
  Exists (SmtPTID prop).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_2 : prop2cnf_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2.
  rewrite <- PreH1, PreH2.
  sep_apply store_SmtProp'_Binary.
  2: (rewrite <- PreH1; exact PreH2).
  Intros op lt rt y z.
  Exists op lt rt y z.
  split_pure_spatial.
  - cancel.
    sepcon_assoc_change.
    reflexivity.
  - repeat split_pures; dump_pre_spatial.
    + exact H0.
    + unfold NULL in *; exact H1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_3_split_goal_1 :
  prop2cnf_which_implies_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  apply prop_cnt_inf_Binary_r with (op := op) (lt := lt).
  exact PreH1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_3_split_goal_2 :
  prop2cnf_which_implies_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  apply prop_cnt_inf_Binary_l with (op := op) (rt := rt).
  exact PreH1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_3 : prop2cnf_which_implies_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_3_split_goal_1.
  Goal_apply proof_of_prop2cnf_which_implies_wit_3_split_goal_2.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_4_split_goal_1 :
  prop2cnf_which_implies_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  simpl in PreH1.
  pose proof SmtProp_size_nonneg lt.
  pose proof SmtProp_size_nonneg rt.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_4_split_goal_2 :
  prop2cnf_which_implies_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  simpl in PreH1.
  pose proof SmtProp_size_nonneg lt.
  pose proof SmtProp_size_nonneg rt.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_4 : prop2cnf_which_implies_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_4_split_goal_1.
  Goal_apply proof_of_prop2cnf_which_implies_wit_4_split_goal_2.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_5_split_goal_1 :
  prop2cnf_which_implies_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  simpl in PreH1.
  pose proof SmtProp_size_nonneg lt.
  pose proof SmtProp_size_nonneg rt.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_5 : prop2cnf_which_implies_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_5_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_6_split_goal_1 :
  prop2cnf_which_implies_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in *.
  simpl in PreH1.
  pose proof SmtProp_size_nonneg lt.
  pose proof SmtProp_size_nonneg rt.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_6 : prop2cnf_which_implies_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_6_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_7_split_goal_1 :
  prop2cnf_which_implies_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH3 in *.
  simpl in PreH2.
  pose proof SmtProp_size_nonneg lt.
  pose proof SmtProp_size_nonneg rt.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_7 : prop2cnf_which_implies_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_7_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_8_split_goal_1 :
  prop2cnf_which_implies_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold make_predata, make_prop2cnf_ret in PreH1.
  pose proof pcnt_upper_incr _ _ _ _ _ _ _ _ PreH1.
  assert (prop_cnt_inf_SmtProp rt <= pcnt') by lia.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_8_split_goal_2 :
  prop2cnf_which_implies_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold make_predata, make_prop2cnf_ret in PreH1.
  pose proof pcnt_upper_incr _ _ _ _ _ _ _ _ PreH1.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_8 : prop2cnf_which_implies_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_8_split_goal_1.
  Goal_apply proof_of_prop2cnf_which_implies_wit_8_split_goal_2.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_9_split_goal_1 :
  prop2cnf_which_implies_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH3 in *.
  simpl in PreH2.
  pose proof SmtProp_size_nonneg lt.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_9 : prop2cnf_which_implies_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_9_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_10 : prop2cnf_which_implies_wit_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_predata.
  Intros y.
  Exists y.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - repeat split_pures; dump_pre_spatial; try assumption.
    pose proof prop_cnt_nneg clist'_2.
    lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_11_split_goal_1 :
  prop2cnf_which_implies_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH4 in *.
  simpl in PreH3.
  simpl.
  pose proof SmtProp_size_nonneg lt'.
  pose proof SmtProp_size_nonneg rt'.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_11_split_goal_2 :
  prop2cnf_which_implies_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH4 in *.
  simpl in PreH3.
  simpl.
  pose proof SmtProp_size_nonneg lt'.
  pose proof SmtProp_size_nonneg rt'.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_11 : prop2cnf_which_implies_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_11_split_goal_1.
  Goal_apply proof_of_prop2cnf_which_implies_wit_11_split_goal_2.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_13 : prop2cnf_which_implies_wit_13.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_predata.
  Exists y''.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - repeat split_pures; dump_pre_spatial.
    + unfold NULL in *; exact PreH1.
    + exact PreH2.
    + lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_15_split_goal_1 :
  prop2cnf_which_implies_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH3.
  simpl.
  assert (Zlength clist'_2 <= Zlength clist + 4 * (1 + SmtProp_size lt' + SmtProp_size rt') - 4) by lia.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_15 : prop2cnf_which_implies_wit_15.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_15_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_17 : prop2cnf_which_implies_wit_17.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2.
  rewrite <- PreH1, PreH2.
  sep_apply store_SmtProp'_Unary.
  2: (rewrite <- PreH1; exact PreH2).
  Intros op prop0 y.
  Exists op prop0 y.
  split_pure_spatial.
  - cancel.
    sepcon_assoc_change.
    reflexivity.
  - repeat split_pures; dump_pre_spatial.
    + exact H0.
    + unfold NULL in *; exact H1.
Qed.


Lemma proof_of_prop2cnf_which_implies_wit_18_split_goal_1 :
  prop2cnf_which_implies_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  pose proof prop_cnt_inf_Unary_r _ _ _ PreH1.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_18 :
  prop2cnf_which_implies_wit_18.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_18_split_goal_1.
Qed.


Lemma proof_of_prop2cnf_which_implies_wit_19_split_goal_1 :
  prop2cnf_which_implies_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  simpl in PreH1.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_19 : prop2cnf_which_implies_wit_19.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_19_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_20_split_goal_1 :
  prop2cnf_which_implies_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in PreH1.
  simpl in PreH1.
  pose proof SmtProp_size_nonneg sub_prop.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_20 : prop2cnf_which_implies_wit_20.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_20_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_21_split_goal_1 :
  prop2cnf_which_implies_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2 in *.
  simpl in PreH1.
  pose proof SmtProp_size_nonneg sub_prop.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_21 : prop2cnf_which_implies_wit_21.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_21_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_22 : prop2cnf_which_implies_wit_22.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_predata.
  Intros y.
  Exists y.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - repeat split_pures; dump_pre_spatial; try assumption.
    pose proof prop_cnt_nneg clist'.
    lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_23_split_goal_1 :
  prop2cnf_which_implies_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH3 in *.
  simpl in PreH2.
  simpl.
  pose proof SmtProp_size_nonneg sub_prop'.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_23_split_goal_2 :
  prop2cnf_which_implies_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH3 in *.
  simpl in PreH2.
  simpl.
  pose proof SmtProp_size_nonneg sub_prop'.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_23 : prop2cnf_which_implies_wit_23.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_23_split_goal_1.
  Goal_apply proof_of_prop2cnf_which_implies_wit_23_split_goal_2.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_25 : prop2cnf_which_implies_wit_25.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_predata.
  Exists y''.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - repeat split_pures; dump_pre_spatial.
    + unfold NULL in *; exact PreH1.
    + exact PreH2.
    + lia.
Qed.


Lemma proof_of_prop2cnf_which_implies_wit_27_split_goal_1 :
  prop2cnf_which_implies_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH2.
  simpl.
  lia.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_27 : prop2cnf_which_implies_wit_27.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prop2cnf_which_implies_wit_27_split_goal_1.
Qed.

Lemma proof_of_prop2cnf_which_implies_wit_29 : prop2cnf_which_implies_wit_29.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  rewrite <- PreH2, PreH1.
  sep_apply store_SmtProp'_Var.
  2: (rewrite <- PreH2; exact PreH1).
  Intros var.
  Exists var.
  split_pure_spatial.
  - cancel; try (sepcon_assoc_change; reflexivity).
  - repeat split_pures; dump_pre_spatial.
    + exact H0.
    + exact H2.
    + unfold NULL in *; exact H1.
Qed.
