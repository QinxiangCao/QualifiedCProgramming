From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_proof_auto.
From SimpleC.EE.QCP_demos_human Require Import sll_c_program.
#[local] Existing Instance sll_c_program.ProgramCEnv | 0.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Local Open Scope sac.

Lemma proof_of_length_safety_wit_2_split_goal_1 : length_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH2, PreH1, Zlength_app, Zlength_cons in PreH4.
  pose proof (Zlength_nonneg l3). lia.
Qed.

Lemma proof_of_length_safety_wit_2_split_goal_2 : length_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Zlength_nonneg l1). int_auto.
Qed.

Lemma proof_of_length_safety_wit_2 : length_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_length_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_length_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_length_entail_wit_1_split_goal_1 : length_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_length_entail_wit_1_split_goal_2 : length_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_length_entail_wit_1 : length_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_length_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_length_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_length_entail_wit_2 : length_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (l1 ++ (p_data :: nil)) l3.
  sep_apply (sllseg_len1 p_2 p_data p_next PreH5).
  sep_apply (sllseg_sllseg p p_2 p_next l1 (p_data :: nil)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + rewrite PreH2, PreH1, <- app_assoc. reflexivity.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + exact PreH4.
Qed.

Lemma proof_of_length_return_wit_1_split_goal_1 : length_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero p_2 l2 PreH4).
  Intros_p Hnil.
  dump_pre_spatial.
  rewrite Hnil, app_nil_r in PreH1. subst. reflexivity.
Qed.

Lemma proof_of_length_return_wit_1_split_goal_spatial : length_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sllseg_sll p p_2 l1 l2).
  rewrite PreH1. cancel.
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

Lemma proof_of_reverse_entail_wit_2_split_goal_1 : reverse_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l2. subst l. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_reverse_entail_wit_2_split_goal_1 l l1 l2 v l2_new v_data).
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_1 : reverse_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v l2 PreH2).
  Intros.
  dump_pre_spatial.
  subst l2.
  rewrite app_nil_r in PreH1.
  subst l.
  rewrite rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_return_wit_1_split_goal_spatial : reverse_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v l2 PreH2).
  Intros.
  cancel.
Qed.

Lemma proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_reverse_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2).
  - Goal_apply (proof_of_reverse_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2).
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

Lemma proof_of_reverse_alter_style1_entail_wit_2_split_goal_1 : reverse_alter_style1_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l2. subst l. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_alter_style1_entail_wit_2 : reverse_alter_style1_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_reverse_alter_style1_entail_wit_2_split_goal_1 l l1 l2 v x xs).
Qed.

Lemma proof_of_reverse_alter_style1_return_wit_1_split_goal_1 : reverse_alter_style1_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v l2 PreH2).
  Intros.
  dump_pre_spatial.
  subst l2.
  rewrite app_nil_r in PreH1.
  subst l.
  rewrite rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial : reverse_alter_style1_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v l2 PreH2).
  Intros.
  cancel.
Qed.

Lemma proof_of_reverse_alter_style1_return_wit_1 : reverse_alter_style1_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2).
  - Goal_apply (proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2).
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

Lemma proof_of_reverse_alter_style2_entail_wit_2_split_goal_1 : reverse_alter_style2_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l2. subst l. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_alter_style2_entail_wit_2 : reverse_alter_style2_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_reverse_alter_style2_entail_wit_2_split_goal_1 l l1 l2 v_inv x xs).
Qed.

Lemma proof_of_reverse_alter_style2_return_wit_1_split_goal_1 : reverse_alter_style2_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v_inv l2 PreH2).
  Intros.
  dump_pre_spatial.
  subst l2.
  rewrite app_nil_r in PreH1.
  subst l.
  rewrite rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial : reverse_alter_style2_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v_inv l2 PreH2).
  Intros.
  cancel.
Qed.

Lemma proof_of_reverse_alter_style2_return_wit_1 : reverse_alter_style2_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial l l1 l2 v_inv PreH1 PreH2).
  - Goal_apply (proof_of_reverse_alter_style2_return_wit_1_split_goal_1 l l1 l2 v_inv PreH1 PreH2).
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_3_split_goal_1 : reverse_alter_style3_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_3 : reverse_alter_style3_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reverse_alter_style3_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 : reverse_alter_style3_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l2. subst l. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma proof_of_reverse_alter_style3_entail_wit_4 : reverse_alter_style3_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l l1 l2 v l2_new v_data PreH1 PreH2 PreH3).
Qed.

Lemma proof_of_reverse_alter_style3_return_wit_1_split_goal_1 : reverse_alter_style3_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v l2 PreH2).
  Intros.
  dump_pre_spatial.
  subst l2.
  rewrite app_nil_r in PreH1.
  subst l.
  rewrite rev_involutive.
  reflexivity.
Qed.

Lemma proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial : reverse_alter_style3_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero v l2 PreH2).
  Intros.
  cancel.
Qed.

Lemma proof_of_reverse_alter_style3_return_wit_1 : reverse_alter_style3_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2).
  - Goal_apply (proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2).
Qed.

Lemma proof_of_append_entail_wit_1_split_goal_1 : append_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_append_entail_wit_1 : append_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_append_entail_wit_2 : append_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH5.
  Exists (l1a ++ t_data :: nil) l1b_new u_data u_next.
  split_pure_spatial.
  - sep_apply (sllseg_len1 t t_data u PreH4).
    sep_apply (sllseg_sllseg x_2 t u l1a (t_data :: nil)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity.
    rewrite <- app_assoc. simpl. rewrite <- PreH1. exact PreH3.
Qed.

Lemma proof_of_append_return_wit_1_split_goal_spatial : append_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero u l1b PreH3).
  Intros_p Hnil. subst l1b.
  rewrite <- PreH4. rewrite <- app_assoc. simpl app.
  sep_apply_r_atomic (sllseg_sll x_2 t l1a (t_data :: l2)).
  cancel (sllseg x_2 t l1a).
  simpl sll. Exists y.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - dump_pre_spatial. unfold NULL. assumption.
Qed.

Lemma proof_of_append_return_wit_1 : append_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_append_return_wit_1_split_goal_spatial l1 l2 x l1n x_data l1a l1b t t_data t_next u x_2 y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_append_return_wit_2_split_goal_1 : append_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero x l1 PreH1).
  Intros_p Hnil. subst l1.
  dump_pre_spatial. subst. reflexivity.
Qed.

Lemma proof_of_append_return_wit_2_split_goal_spatial : append_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero x l1 PreH1).
  Intros_p Hnil.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_append_return_wit_2 : append_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1).
  - Goal_apply (proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1).
Qed.

Lemma proof_of_append_long_entail_wit_1_split_goal_1 : append_long_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_append_long_entail_wit_1 : append_long_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_long_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_append_long_entail_wit_2 : append_long_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH4.
  Exists (l1a ++ b :: nil) c l1d un.
  split_pure_spatial.
  - sep_apply (sllseg_len1 t b u PreH5).
    sep_apply (sllseg_sllseg x_2 t u l1a (b :: nil)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity.
    rewrite <- app_assoc. simpl. rewrite <- PreH1. exact PreH3.
Qed.

Lemma proof_of_append_long_return_wit_1_split_goal_spatial : append_long_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero u l1c PreH3).
  Intros_p Hnil. subst l1c.
  rewrite <- PreH4. rewrite <- app_assoc. simpl app.
  sep_apply_r_atomic (sllseg_sll x_2 t l1a (b :: l2)).
  cancel (sllseg x_2 t l1a).
  simpl sll. Exists y.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - dump_pre_spatial. unfold NULL. assumption.
Qed.

Lemma proof_of_append_long_return_wit_1 : append_long_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_append_long_return_wit_1_split_goal_spatial l1 l2 x a l1b xn l1a b l1c t t_next u x_2 y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_append_long_return_wit_2_split_goal_1 : append_long_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero xn l1b PreH1).
  Intros_p Hnil. subst l1b.
  dump_pre_spatial. subst. reflexivity.
Qed.

Lemma proof_of_append_long_return_wit_2_split_goal_spatial : append_long_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero xn l1b PreH1).
  Intros_p Hnil.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_append_long_return_wit_2 : append_long_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3).
  - Goal_apply (proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3).
Qed.

Lemma proof_of_append_long_return_wit_3_split_goal_1 : append_long_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero x l1 PreH1).
  Intros_p Hnil. subst l1.
  dump_pre_spatial. subst. reflexivity.
Qed.

Lemma proof_of_append_long_return_wit_3_split_goal_spatial : append_long_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero x l1 PreH1).
  Intros_p Hnil.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_append_long_return_wit_3 : append_long_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_append_long_return_wit_3_split_goal_spatial l1 x PreH1).
  - Goal_apply (proof_of_append_long_return_wit_3_split_goal_1 l1 l2 x PreH1).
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
  sep_apply (sll_not_zero pt_v l1b PreH2).
  Intros q a xs.
  assert (Htail : l1b = a :: xs) by assumption.
  Exists (l1a ++ a :: nil) xs q.
  split_pure_spatial.
  - sep_apply (sllbseg_len1 pt pt_v a PreH2).
    sep_apply (sllbseg_sllbseg (&("x")) pt (&(pt_v # struct "list" ->ₛ "next")) l1a (a :: nil)).
    cancel.
  - dump_pre_spatial.
    rewrite <- app_assoc. simpl. rewrite <- Htail. exact PreH1.
Qed.

Lemma proof_of_append_2p_return_wit_1_split_goal_spatial : append_2p_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero pt_v l1b PreH2).
  Intros_p Hnil.
  subst l1b. rewrite app_nil_r in PreH1. subst l1.
  sep_apply (sllseg_sll pres_v y l1a l2).
  cancel.
Qed.

Lemma proof_of_append_2p_return_wit_1 : append_2p_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_append_2p_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_append_2p_which_implies_wit_1 : append_2p_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst pt_v.
  sep_apply (sllbseg_2_sllseg pres pt y l1a).
  Intros pres_v. Exists pres_v. cancel.
Qed.

