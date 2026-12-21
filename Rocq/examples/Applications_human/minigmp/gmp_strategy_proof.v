From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_c_program gmp_strategy_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Local Open Scope sac.
Local Open Scope string.

Lemma gmp_strategy1_correctness : gmp_strategy1.
Proof.
  pre_process_default.
  unfold mpd_store_Z_compact, mpd_store_Z, is_compact_Z.
  Intros data.
  LLM_pre_process ltac:(lia).
  split_pure_spatial.
  - Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    Exists data.
    split_pure_spatial.
    + cancel.
    + split_pures.
      * dump_pre_spatial.
        destruct H0 as [Hval [_ Hbound]].
        split; assumption.
      * dump_pre_spatial.
        rewrite <- H.
        exact H1.
  - dump_pre_spatial.
    refine (ex_intro _ data _).
    destruct H0 as [? [? ?]].
    split; [assumption | split; [symmetry; assumption | tauto]].
Qed.

Lemma gmp_strategy2_correctness : gmp_strategy2.
Proof.
  pre_process_default.
  cbn [poly_store poly_undef_store].
  unfold store_Z.
  Intros ptr size cap.
  Exists ptr size cap.
  LLM_pre_process ltac:(lia).
  split_pure_spatial.
  - cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_size") # Int |-> size).
    cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap).
    cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> ptr).
    cancel (mpd_store_Z_compact UINT_MOD ptr (Zabs n) (Zabs size)).
    cancel (UIntArray.undef_seg ptr (Zabs size) cap).
    Intros_r y.
    apply_sepcon_adjoint.
    normalize.
    Split.
    + Split.
      * Left; Left.
        cancel.
      * Left; Right.
        cancel.
    + Right.
      cancel.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
Qed.

Lemma gmp_strategy3_correctness : gmp_strategy3.
Proof.
  pre_process_default.
  cbn [poly_store poly_undef_store].
  cancel.
  Intros_r size n cap ptr.
  apply_sepcon_adjoint.
  Intros_p Hz.
  Intros_p Hsign.
  unfold store_Z.
  Exists ptr size cap.
  LLM_pre_process ltac:(lia).
Qed.

Lemma gmp_strategy4_correctness : gmp_strategy4.
Proof.
  pre_process_default.
  cbn [poly_store poly_undef_store].
  unfold store_Z_remain_size.
  Intros ptr old_size cap.
  Exists ptr old_size cap.
  LLM_pre_process ltac:(lia).
  split_pure_spatial.
  - cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_size") # Int |-> old_size).
    cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap).
    cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> ptr).
    cancel (mpd_store_Z_compact UINT_MOD ptr (Zabs n) (Zabs size)).
    cancel (UIntArray.undef_seg ptr (Zabs size) cap).
    Intros_r y.
    apply_sepcon_adjoint.
    normalize.
    Split.
    + Split.
      * Left; Left.
        cancel.
      * Left; Right.
        cancel.
    + Right.
      cancel.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
Qed.
