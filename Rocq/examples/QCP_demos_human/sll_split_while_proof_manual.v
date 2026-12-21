From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_split_while_c_program.
#[local] Existing Instance sll_split_while_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import sll_split_while_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_split_while_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_human.sll_merge_rel_lib.
Local Open Scope sac.

Lemma proof_of_split_while_entail_wit_2_2_split_goal_1 : split_while_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x_next l1_new PreH1).
  Intros_p Hnil. subst l1_new.
  dump_pre_spatial.
  unfold split_rec_rel in PreH2.
  prog_nf in PreH2.
  rewrite (program_para_equiv split_rec_rel_unfold) in PreH2.
  unfold split_rec_rel_f in PreH2.
  prog_nf in PreH2.
  unfold reversepair in PreH2.
  prog_nf in PreH2.
  unfold split_rec_rel.
  rewrite (program_para_equiv split_rec_rel_unfold).
  unfold split_rec_rel_f.
  exact PreH2.
Qed.

Lemma proof_of_split_while_entail_wit_2_2_split_goal_spatial : split_while_entail_wit_2_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x_next l1_new PreH1).
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_split_while_entail_wit_2_2 : split_while_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_split_while_entail_wit_2_2_split_goal_spatial.
  - Goal_apply proof_of_split_while_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_split_while_return_wit_1_split_goal_1 : split_while_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x l PreH1).
  Intros_p Hnil. subst l.
  dump_pre_spatial.
  unfold split_rec_rel in PreH2.
  prog_nf in PreH2.
  rewrite (program_para_equiv split_rec_rel_unfold) in PreH2.
  unfold split_rec_rel_f in PreH2.
  prog_nf in PreH2.
  exact PreH2.
Qed.

Lemma proof_of_split_while_return_wit_1_split_goal_spatial : split_while_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x l PreH1).
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_split_while_return_wit_1 : split_while_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_split_while_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_split_while_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_split_while_which_implies_wit_2_split_goal_1 : split_while_which_implies_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  apply split_rel_eval_xnotnil.
  exact PreH1.
Qed.

Lemma proof_of_split_while_which_implies_wit_2 : split_while_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_split_while_which_implies_wit_2_split_goal_1.
Qed.

Lemma proof_of_split_while_which_implies_wit_4_split_goal_1 : split_while_which_implies_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  unfold split_rec_rel in PreH1.
  prog_nf in PreH1.
  erewrite (program_para_equiv split_rec_rel_unfold) in PreH1.
  unfold split_rec_rel_f in PreH1.
  prog_nf in PreH1.
  setoid_rewrite bind_2_reversepair_equiv_Id in PreH1.
  prog_nf in PreH1.
  rewrite bind_ret_right in PreH1.
  exact PreH1.
Qed.

Lemma proof_of_split_while_which_implies_wit_4 : split_while_which_implies_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_split_while_which_implies_wit_4_split_goal_1.
Qed.

