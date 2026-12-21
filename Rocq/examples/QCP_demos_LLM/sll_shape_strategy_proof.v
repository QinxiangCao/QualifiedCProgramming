From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_LLM Require Import sll_shape_c_program.
#[local] Existing Instance sll_shape_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_shape_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma sll_shape_strategy3_correctness : sll_shape_strategy3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply listrep_zero; auto.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy4_correctness : sll_shape_strategy4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold listrep. Exists nil.
  simpl sll. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy5_correctness : sll_shape_strategy5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p = 0) (0 = p)).
  Intros.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  destruct H ; subst ; unfold listrep ; Exists nil ; simpl sll ;Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy6_correctness : sll_shape_strategy6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p = 0) (0 = p)).
  Intros.
  sep_apply listrep_zero.
  - Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  - destruct H ; auto.
Qed.

Lemma sll_shape_strategy14_correctness : sll_shape_strategy14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  unfold lseg. Exists nil. simpl sllseg. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy15_correctness : sll_shape_strategy15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold lseg. Exists nil. simpl sllseg.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma sll_shape_strategy7_correctness : sll_shape_strategy7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma sll_shape_strategy10_correctness : sll_shape_strategy10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply lseg_listrep. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy16_correctness : sll_shape_strategy16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  rewrite <- (logic_equiv_coq_prop_or (q <> 0) (0 <> q)).
  Intros. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (lseg_len1 q h z).
  - sep_apply (lseg_lseg p q z). Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  - destruct H ; auto.
Qed.

Lemma sll_shape_strategy8_correctness : sll_shape_strategy8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  sep_apply (listrep_nonzero p) ; auto.
  Intros y a.
  Exists a y.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r q.
  rewrite <- derivable1_wand_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy9_correctness : sll_shape_strategy9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (lseg_len1 p) ; auto.
  sep_apply lseg_listrep. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy11_correctness : sll_shape_strategy11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Split ; [Left | Right] ; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  all: LLM_pre_process ltac:(lia || int_auto).
  all: sep_apply_l_atomic (lseg_len1 p x y H0).
  all: sep_apply_l_atomic (lseg_listrep p y).
  all: cancel.
Qed.

Lemma sll_shape_strategy17_correctness : sll_shape_strategy17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (lseg_len1 p); auto.
  sep_apply lseg_lseg. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy18_correctness : sll_shape_strategy18.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply lseg_lseg.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy19_correctness : sll_shape_strategy19.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  unfold lseg. Exists nil. simpl sllseg. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy20_correctness : sll_shape_strategy20.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  unfold lseg. Exists nil. simpl. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy21_correctness : sll_shape_strategy21.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst q.
  unfold listrep, lseg.
  Intros l.
  Exists l.
  revert p.
  induction l; intros p.
  - simpl. Intros_p Hp. subst p. cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. unfold NULL. reflexivity.
  - simpl. Intros y. Exists y. sep_apply IHl.
    split_pure_spatial.
    + cancel (&(p # struct "list" ->ₛ "data") # Int |-> a).
      cancel (&(p # struct "list" ->ₛ "next") # Ptr |-> y).
      cancel (sllseg y 0 l).
    + dump_pre_spatial. exact H.
Qed.

Lemma sll_shape_strategy23_correctness : sll_shape_strategy23.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold lseg.
  Exists (@nil Z).
  normalize.
  simpl.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma sll_shape_strategy24_correctness : sll_shape_strategy24.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p.
  unfold lseg.
  Intros l.
  destruct l as [| a l0].
  - simpl. Intros_p Hq. subst q. cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. unfold NULL. reflexivity.
  - simpl. Intros z. contradiction.
Qed.

Lemma sll_shape_strategy25_correctness : sll_shape_strategy25.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p.
  unfold lseg, listrep.
  Intros l.
  Intros l'.
  sep_apply (sllseg_sll q q l l').
  Exists (@app Z l l').
  cancel.
Qed.

Lemma sll_shape_strategy22_correctness : sll_shape_strategy22.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store].
  rewrite <- logic_equiv_coq_prop_or.
  rewrite <- logic_equiv_coq_prop_or.
  Intros_p Hpq.
  Intros_p Hp.
  assert (Hpne : p <> q) by (destruct Hpq as [H | H]; [exact H | intro Hc; apply H; symmetry; exact Hc]).
  unfold lseg.
  Intros l.
  sep_apply (sllseg_unfold_head p q l Hpne).
  Intros a z l'.
  Exists a z.
  unfold lseg.
  Exists l'.
  rewrite <- logic_equiv_coq_prop_or.
  rewrite <- logic_equiv_coq_prop_or.
  normalize.
  split_pure_spatial.
  - cancel (&(p # struct "list" ->ₛ "data") # Int |-> a).
    cancel (&(p # struct "list" ->ₛ "next") # Ptr |-> z).
    cancel (sllseg z q l').
    Intros_r v.
    Intros_r n.
    apply_sepcon_adjoint.
    normalize.
    cancel ((poly_store FET_int &(p # struct "list" ->ₛ "data") v) || (poly_store FET_ptr &(p # struct "list" ->ₛ "next") n)).
  - split_pures.
    + dump_pre_spatial. left; exact Hpne.
    + dump_pre_spatial. exact Hp.
Qed.
