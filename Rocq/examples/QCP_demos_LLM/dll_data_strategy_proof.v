From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_LLM Require Import dll_data_c_program.
#[local] Existing Instance dll_data_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import dll_data_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import dll_shape_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma dll_data_strategy1_correctness : dll_data_strategy1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dll_zero 0 prev l eq_refl).
  cancel.
Qed.

Lemma dll_data_strategy2_correctness : dll_data_strategy2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros_p Hl.
  subst l.
  cbn [dlistrep generic_dlistrep].
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma dll_data_strategy3_correctness : dll_data_strategy3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros_p H.
  split_pure_spatial.
  - Intros_r l. Intros_r prev.
    apply_sepcon_adjoint.
    Intros_p Hl. subst l.
    destruct H as [H | H]; subst p;
      cbn [dlistrep generic_dlistrep];
      LLM_pre_process ltac:(lia || int_auto).
  - dump_pre_spatial. exact H.
Qed.

Lemma dll_data_strategy4_correctness : dll_data_strategy4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros_p H.
  assert (Hp : p = 0) by (destruct H; lia).
  sep_apply (dll_zero p prev l Hp).
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma dll_data_strategy12_correctness : dll_data_strategy12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros_p Hqr. Intros_p Hxq. Intros_p Hl.
  subst r x l1. cbn [dllseg generic_dllseg].
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma dll_data_strategy7_correctness : dll_data_strategy7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst x.
  Intros_p Hl2. subst l2.
  sep_apply_l_atomic (dllseg_dlistrep p s q r l1 l3).
  cancel.
Qed.

Lemma dll_data_strategy13_correctness : dll_data_strategy13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cancel (&( s # struct "list" ->ₛ "next") # Ptr |-> n).
  Intros_r l. Intros_r l0. Intros_r x.
  Intros_r p. Intros_r q. Intros_r y.
  apply_sepcon_adjoint. cancel.
  subst m.
  Intros_p Hl. subst l.
  sep_apply_l_atomic (dllseg_len1 s y n x H0).
  sep_apply_l_atomic (dllseg_dllseg p s n q y s l0 (x :: nil)%list).
  cancel.
Qed.

Lemma dll_data_strategy14_correctness : dll_data_strategy14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpm : p <> m).
  { intro Heq. apply H. symmetry. exact Heq. }
  sep_apply_l_atomic (dllseg_head_neq_destruct_tail p m q s l Hpm).
  Intros y. Intros l0. Intros x.
  Exists x. Exists y. Exists l0.
  split_pure_spatial.
  - cancel (dllseg p s q y l0).
    cancel (&( s # struct "list" ->ₛ "prev") # Ptr |-> y).
    cancel (&( s # struct "list" ->ₛ "next") # Ptr |-> m).
    cancel (&( s # struct "list" ->ₛ "data") # Int |-> x).
    Intros_r n. apply_sepcon_adjoint.
    cancel (&(s # struct "list" ->ₛ "prev") # Ptr |-> n).
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H0.
Qed.

Lemma dll_data_strategy15_correctness : dll_data_strategy15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t x.
  Intros_p Hl2. subst l2.
  sep_apply_l_atomic (dllseg_dlistrep p s q r l1 l3).
  cancel.
Qed.

Lemma dll_data_strategy16_correctness : dll_data_strategy16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqs : q <> s).
  { intro Heq. apply H. symmetry. exact Heq. }
  sep_apply_l_atomic (dllseg_head_neq_destruct_tail' p m q s l Hqs).
  Intros y. Intros l0. Intros x.
  Exists x. Exists y. Exists l0.
  split_pure_spatial.
  - cancel (dllseg p s q y l0).
    cancel (&( s # struct "list" ->ₛ "prev") # Ptr |-> y).
    cancel (&( s # struct "list" ->ₛ "next") # Ptr |-> m).
    cancel (&( s # struct "list" ->ₛ "data") # Int |-> x).
    Intros_r n. apply_sepcon_adjoint.
    cancel (&(s # struct "list" ->ₛ "next") # Ptr |-> n).
    cancel.
  - dump_pre_spatial. exact H1.
Qed.

Lemma dll_data_strategy8_correctness : dll_data_strategy8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros_p Hxy. Intros_p Hll.
  subst y l2. cancel.
Qed.

Lemma dll_data_strategy11_correctness : dll_data_strategy11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst r s.
  Intros_p Hl. subst l. cbn [dllseg generic_dllseg].
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma dll_data_strategy5_correctness : dll_data_strategy5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros_p Hnz.
  assert (Hp : p <> 0).
  { destruct Hnz as [Hnz | Hnz]; [exact Hnz|].
    intro Hp0. apply Hnz. symmetry. exact Hp0. }
  sep_apply_l_atomic (dll_not_zero p prev l Hp).
  Intros y. Intros x. Intros l0.
  Exists x. Exists y. Exists l0.
  rewrite <- logic_equiv_coq_prop_or.
  split_pure_spatial.
  - cancel (dlistrep y p l0).
    cancel (&( p # struct "list" ->ₛ "prev") # Ptr |-> prev).
    cancel (&( p # struct "list" ->ₛ "next") # Ptr |-> y).
    cancel (&( p # struct "list" ->ₛ "data") # Int |-> x).
    Intros_r q. apply_sepcon_adjoint.
    cancel ((&(p # struct "list" ->ₛ "data") # Int |-> q) ||
      (&(p # struct "list" ->ₛ "next") # Ptr |-> q) ||
      (&(p # struct "list" ->ₛ "prev") # Ptr |-> q)).
    cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma dll_data_strategy6_correctness : dll_data_strategy6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros_p Hnz.
  split_pure_spatial.
  - Intros_r l. Intros_r x. Intros_r l0.
    Intros_r prev. Intros_r y.
    apply_sepcon_adjoint.
    Intros_p Hl. subst l. cbn [dlistrep generic_dlistrep].
    Exists y.
    fold dlistrep.
    split_pure_spatial.
    + cancel.
      cancel.
      cancel.
    + dump_pre_spatial.
      destruct Hnz as [Hnz | Hnz]; [exact Hnz|].
      intro Hp0. apply Hnz. symmetry. exact Hp0.
  - dump_pre_spatial. exact Hnz.
Qed.
