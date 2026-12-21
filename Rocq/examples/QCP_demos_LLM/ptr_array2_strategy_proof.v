From AUXLib Require Import int_auto.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma ptr_array2_strategy1_correctness : ptr_array2_strategy1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  prop_apply (CharPtrArray2.full_Zlength p n rows).
  Intros.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i p i n rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil inhabitant) by lia.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows
inhabitant)) (Znth i rows inhabitant)) with (CharArray.full row_ptr (Zlength (Znth i rows inhabitant)) (Znth i rows inhabitant)).
    normalize.
    cancel (CharPtrArray2.missing_i p n i row_ptr rows).
    cancel (CharArray.full row_ptr (Zlength (Znth i rows inhabitant)) (Znth i rows inhabitant)).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros.
    subst v.
    cancel.
Qed.

Lemma ptr_array2_strategy4_correctness : ptr_array2_strategy4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros_p H.
  subst rows2.
  cancel.
Qed.

Lemma ptr_array2_strategy5_correctness : ptr_array2_strategy5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma ptr_array2_strategy2_correctness : ptr_array2_strategy2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  pose proof (CharPtrArray2.missing_i_merge_to_full
        p i n row_ptr rows (Znth i rows inhabitant)) as Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
(Zlength (Znth i rows inhabitant))
(Znth i rows inhabitant)) with (CharArray.full row_ptr (Zlength (Znth i rows inhabitant)) (Znth i rows inhabitant)) in Hmerge.
  sep_apply Hmerge ; try lia.
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.
