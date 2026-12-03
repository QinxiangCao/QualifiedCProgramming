From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma int_ptr_array2_strategy1_correctness : int_ptr_array2_strategy1.
Proof.
  pre_process_default.
  prop_apply (IntPtrArray2.full_Zlength p n rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i p i n rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil inhabitant) by lia.
    change (IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows inhabitant)) (Znth i rows inhabitant)) with (IntArray.full row_ptr (Zlength (Znth i rows inhabitant)) (Znth i rows inhabitant)).
    normalize.
    cancel (IntPtrArray2.missing_i p n i row_ptr rows).
    cancel (IntArray.full row_ptr (Zlength (Znth i rows inhabitant)) (Znth i rows inhabitant)).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros.
    subst v.
    entailer!.
Qed.

Lemma int_ptr_array2_strategy4_correctness : int_ptr_array2_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst rows2.
  cancel.
Qed.
