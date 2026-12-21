From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_c_program.
#[local] Existing Instance sll_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import sll_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Local Open Scope sac.

Lemma proof_of_length_safety_wit_2_split_goal_1 : length_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst.
  rewrite Zlength_app, Zlength_cons in *.
  pose proof (Zlength_nonneg l3).
  lia.
Qed.

Lemma proof_of_length_safety_wit_2_split_goal_2 : length_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Zlength_nonneg l1).
  lia.
Qed.

Lemma proof_of_length_safety_wit_2 : length_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_length_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_length_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_length_entail_wit_1_split_goal_1 : length_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_length_entail_wit_1_split_goal_2 : length_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_length_entail_wit_1 : length_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_length_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_length_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_length_entail_wit_3 : length_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (l1 ++ pdata :: nil) l3.
  split_pure_spatial.
  - sep_apply_l_atomic (sllseg_len1 p_2 pdata pnext ltac:(auto)).
    sep_apply_l_atomic (sllseg_sllseg p p_2 pnext l1 (pdata :: nil)).
    cancel.
  - split_pures; dump_pre_spatial.
    + subst l l2. rewrite <- app_assoc. reflexivity.
    + assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_length_return_wit_1_split_goal_1 : length_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero p_2 l2 ltac:(auto)).
  Intros_p Hnil.
  dump_pre_spatial.
  subst l2 l. rewrite app_nil_r. assumption.
Qed.

Lemma proof_of_length_return_wit_1_split_goal_spatial : length_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  apply (sllseg_sll p p_2 l1 l2).
Qed.

Lemma proof_of_length_return_wit_1 : length_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_length_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_length_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_entail_wit_1_split_goal_1 : reverse_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_entail_wit_3_split_goal_1 : reverse_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_entail_wit_3 : reverse_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_1 : reverse_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst.
  rewrite app_nil_r, rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_spatial : reverse_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_reverse_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 : reverse_alter_style1_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_reverse_alter_style1_entail_wit_1 : reverse_alter_style1_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style1_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style1_entail_wit_3_split_goal_1 : reverse_alter_style1_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_alter_style1_entail_wit_3 : reverse_alter_style1_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style1_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style1_return_wit_1_split_goal_1 : reverse_alter_style1_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst.
  rewrite app_nil_r, rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial : reverse_alter_style1_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_reverse_alter_style1_return_wit_1 : reverse_alter_style1_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_reverse_alter_style1_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 : reverse_alter_style2_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_reverse_alter_style2_entail_wit_1 : reverse_alter_style2_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style2_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style2_entail_wit_3_split_goal_1 : reverse_alter_style2_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_alter_style2_entail_wit_3 : reverse_alter_style2_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style2_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style2_return_wit_1_split_goal_1 : reverse_alter_style2_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst.
  rewrite app_nil_r, rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial : reverse_alter_style2_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_reverse_alter_style2_return_wit_1 : reverse_alter_style2_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_reverse_alter_style2_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_2_split_goal_1 : reverse_alter_style3_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_2 : reverse_alter_style3_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style3_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 : reverse_alter_style3_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_4 : reverse_alter_style3_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style3_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style3_return_wit_1_split_goal_1 : reverse_alter_style3_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst.
  rewrite app_nil_r, rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial : reverse_alter_style3_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?xs |-- _ => sep_apply (sll_zero p xs ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_reverse_alter_style3_return_wit_1 : reverse_alter_style3_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_reverse_alter_style3_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_append_entail_wit_2_split_goal_1 : append_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_append_entail_wit_2 : append_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_append_entail_wit_4 : append_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t_next l1b.
  Exists (l1a ++ (t_data :: nil)) l1b_new udata unext.
  sep_apply (sllseg_len1 t t_data u ltac:(auto)).
  sep_apply (sllseg_sllseg x t u l1a (t_data :: nil)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity.
    rewrite <- app_assoc. simpl. assumption.
Qed.

Lemma proof_of_append_return_wit_1 : append_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero u l1b ltac:(assumption)).
  Intros_p Hnil.
  subst l1b l1.
  rewrite <- app_assoc.
  simpl app.
  sep_apply_r_atomic (sllseg_sll x t l1a (t_data :: l2)).
  cancel (sllseg x t l1a).
  simpl sll.
  cbn [poly_store].
  Exists y.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_append_return_wit_2_split_goal_1 : append_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?l |-- _ => sep_apply (sll_zero p l ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst; reflexivity.
Qed.

Lemma proof_of_append_return_wit_2_split_goal_spatial : append_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?l |-- _ => sep_apply (sll_zero p l ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_append_return_wit_2 : append_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_append_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_append_long_entail_wit_2_split_goal_1 : append_long_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_append_long_entail_wit_2 : append_long_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_long_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_append_long_entail_wit_4 : append_long_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t_next l1c.
  Exists (l1a ++ (b :: nil)) c l1d un.
  sep_apply (sllseg_len1 t b u ltac:(auto)).
  sep_apply (sllseg_sllseg x t u l1a (b :: nil)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity.
    rewrite <- app_assoc. simpl. assumption.
Qed.

Lemma proof_of_append_long_return_wit_1 : append_long_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero u l1c ltac:(assumption)).
  Intros_p Hnil.
  subst l1c l1.
  rewrite <- app_assoc.
  simpl app.
  sep_apply_r_atomic (sllseg_sll x t l1a (b :: l2)).
  cancel (sllseg x t l1a).
  simpl sll.
  cbn [poly_store].
  Exists y.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_append_long_return_wit_2_split_goal_1 : append_long_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?l |-- _ => sep_apply (sll_zero p l ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst; reflexivity.
Qed.

Lemma proof_of_append_long_return_wit_2_split_goal_spatial : append_long_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?l |-- _ => sep_apply (sll_zero p l ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_append_long_return_wit_2 : append_long_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_long_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_append_long_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_append_long_return_wit_3_split_goal_1 : append_long_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?l |-- _ => sep_apply (sll_zero p l ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  dump_pre_spatial.
  subst; reflexivity.
Qed.

Lemma proof_of_append_long_return_wit_3_split_goal_spatial : append_long_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- sll ?p ?l |-- _ => sep_apply (sll_zero p l ltac:(unfold NULL; lia))
  end.
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_append_long_return_wit_3 : append_long_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_long_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_append_long_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_append_2p_entail_wit_1 : append_2p_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) l1.
  simpl sllbseg. simpl app.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_append_2p_entail_wit_2 : append_2p_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_not_zero ptvv l1b PreH2).
  Intros q a xs.
  assert (Htail : l1b = a :: xs) by assumption.
  Exists (l1a ++ a :: nil) xs q.
  split_pure_spatial.
  - sep_apply_l_atomic (sllbseg_len1 ptv ptvv a PreH2).
    sep_apply_l_atomic (sllbseg_sllbseg (&("x")) ptv (&(ptvv # struct "list" ->ₛ "next")) l1a (a :: nil)).
    cancel.
  - dump_pre_spatial.
    rewrite <- app_assoc. simpl. rewrite <- Htail. exact PreH1.
Qed.

Lemma proof_of_append_2p_entail_wit_3 : append_2p_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero ptvv l1b ltac:(unfold NULL; lia)).
  Intros_p Hnil.
  subst l1b.
  rewrite app_nil_r in *.
  subst l1.
  sep_apply (sllbseg_2_sllseg (&("x")) ptv y l1a).
  Intros presv.
  Exists presv.
  cancel.
  cancel ((&("x")) # Ptr |-> presv).
  cancel (sllseg presv y l1a).
Qed.

Lemma proof_of_append_2p_return_wit_1_split_goal_spatial : append_2p_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (sllseg_sll presv y l1 l2).
Qed.

Lemma proof_of_append_2p_return_wit_1 : append_2p_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_2p_return_wit_1_split_goal_spatial.
Qed.

