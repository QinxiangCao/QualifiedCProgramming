From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_LLM Require Import dll_shape_c_program.
#[local] Existing Instance dll_shape_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import dll_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import dll_shape_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma dll_shape_strategy1_correctness : dll_shape_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply dlistrep_zero.
  - Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  - unfold NULL. lia.
Qed.

Lemma dll_shape_strategy2_correctness : dll_shape_strategy2.
  LLM_pre_process ltac:(lia || int_auto).
  Exists nil.
  unfold dlistrep.
  simpl.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold NULL.
    reflexivity.
Qed.

Lemma dll_shape_strategy3_correctness : dll_shape_strategy3.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p = 0) (0 = p)).
  Intros.
  split_pure_spatial.
  + Intros_r x.
    apply_sepcon_adjoint.
    assert (Hp0 : p = 0) by (destruct H; lia).
    subst p.
    Exists nil.
    unfold dlistrep.
    simpl.
    split_pure_spatial.
    * cancel.
    * dump_pre_spatial.
      unfold NULL.
      reflexivity.
  + dump_pre_spatial.
    exact H.
Qed.

Lemma dll_shape_strategy4_correctness : dll_shape_strategy4.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p = 0) (0 = p)).
  Intros.
  sep_apply dlistrep_zero.
  - Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  - destruct H ; auto.
Qed.

Lemma dll_shape_strategy12_correctness : dll_shape_strategy12.
  LLM_pre_process ltac:(lia || int_auto).
  Intros.
  subst.
  unfold dllseg_shape at 1.
  Exists nil.
  unfold dllseg.
  simpl.
  split_pure_spatial.
  - cancel (dlistrep_shape p r).
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma dll_shape_strategy7_correctness : dll_shape_strategy7.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  sep_apply dllseg_dlistrep_shape. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.


Lemma dll_shape_strategy13_correctness : dll_shape_strategy13.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]). Intros_r x p. Intros_r y q.
  subst.
  apply_sepcon_adjoint.
  aggressive_pre_process.
  assert (Hs : s <> NULL) by (unfold NULL; auto).
  exact (dllseg_shape_extend_tail_len1 p q y s n x Hs).
Qed.

Lemma dll_shape_strategy14_correctness : dll_shape_strategy14.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  sep_apply dllseg_split_tail ; try lia.
  Intros z a.
  Exists a z.
  split_pure_spatial.
  - cancel (dllseg_shape p q z s).
    cancel (&(s # struct "list" ->ₛ "data") # Int |-> a).
    cancel (&(s # struct "list" ->ₛ "next") # Ptr |-> m).
    cancel (&(s # struct "list" ->ₛ "prev") # Ptr |-> z).
    Intros_r n.
    apply_sepcon_adjoint.
    Intros. cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma dll_shape_strategy8_correctness : dll_shape_strategy8.
  LLM_pre_process ltac:(lia || int_auto).
  Intros. subst. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma dll_shape_strategy11_correctness : dll_shape_strategy11.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  unfold dllseg_shape at 1.
  Exists nil.
  unfold dllseg.
  simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma dll_shape_strategy15_correctness : dll_shape_strategy15.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  sep_apply dllseg_dlistrep_shape. cancel.
Qed.

Lemma dll_shape_strategy5_correctness : dll_shape_strategy5.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H ; auto).
  sep_apply dlistrep_not_zero ; unfold NULL ; try auto.
  Intros v y.
  Exists v y.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]). Intros_r q.
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma dll_shape_strategy6_correctness : dll_shape_strategy6.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r prev x.
  Intros_r y.
  apply_sepcon_adjoint.
  assert (p <> 0) by (destruct H ; auto).
  sep_apply dllseg_shape_len1 ; try (unfold NULL ; auto).
  sep_apply dllseg_dlistrep_shape. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma dll_shape_strategy16_correctness : dll_shape_strategy16.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  sep_apply dllseg_split_tail' ; try lia.
  Intros z a.
  Exists a z.
  LLM_pre_process ltac:(lia || int_auto).
  cancel (dllseg_shape p q z s).
  cancel (&(s # struct "list" ->ₛ "data") # Int |-> a).
  cancel (&(s # struct "list" ->ₛ "next") # Ptr |-> m).
  cancel (&(s # struct "list" ->ₛ "prev") # Ptr |-> z).
  Intros_r n.
  apply_sepcon_adjoint.
  Intros. cancel.
Qed.
