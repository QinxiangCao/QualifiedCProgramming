From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.Verification.BuiltIn Require Import string_literal_strategy_goal.
Import naive_C_Rules.
Local Open Scope sac.

Lemma string_literal_strategy1_correctness : string_literal_strategy1.
Proof.
  pre_process_default.
  subst addr.
  sep_apply (GlobalStrings_split LitMap s).
  cancel.
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy3_correctness : string_literal_strategy3.
Proof.
  pre_process_default.
  subst addr.
  assert (Hfresh : ~ List.In s l) by (unfold StringNotIn in *; assumption).
  sep_apply (GlobalStrings_missing_split LitMap l s Hfresh).
  cancel.
  all: try (apply_sepcon_adjoint; normalize; cancel); try entailer!.
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy5_correctness : string_literal_strategy5.
Proof.
  pre_process_default.
  unfold store_stringLit.
  entailer!.
  cancel.
  Intros_r v.
  apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy6_correctness : string_literal_strategy6.
Proof.
  pre_process_default.
  Intros_p H. subst s2. cancel.
Qed.

Lemma string_literal_strategy7_correctness : string_literal_strategy7.
Proof.
  pre_process_default.
  subst addr.
  sep_apply (GlobalStrings_split_existing LitMap s).
  cancel.
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy8_correctness : string_literal_strategy8.
Proof.
  pre_process_default.
  unfold store_string.
  entailer!.
  cancel.
  Intros_r v.
  apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy2_correctness : string_literal_strategy2.
Proof.
  pre_process_default.
  sep_apply (GlobalStrings_merge LitMap s).
  cancel.
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy4_correctness : string_literal_strategy4.
Proof.
  pre_process_default.
  sep_apply (GlobalStrings_missing_merge LitMap l s).
  cancel.
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy9_correctness : string_literal_strategy9.
Proof.
  pre_process_default.
  all: unfold StringNotIn, StringLookup in *.
  all: entailer!; simpl in *; try solve [intuition congruence].
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy10_correctness : string_literal_strategy10.
Proof.
  pre_process_default.
  all: unfold StringNotIn, StringLookup in *.
  all: entailer!; simpl in *; try solve [intuition congruence].
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy11_correctness : string_literal_strategy11.
Proof.
  pre_process_default.
  all: unfold StringNotIn, StringLookup in *.
  all: entailer!; simpl in *; try solve [intuition congruence].
  Intros_r addr.
  apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy12_correctness : string_literal_strategy12.
Proof.
  pre_process_default.
  all: unfold StringNotIn, StringLookup in *.
  all: entailer!; simpl in *; try solve [intuition congruence].
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy13_correctness : string_literal_strategy13.
Proof.
  pre_process_default.
  all: unfold StringNotIn, StringLookup in *.
  all: entailer!; simpl in *; try solve [intuition congruence].
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy14_correctness : string_literal_strategy14.
Proof.
  pre_process_default.
  all: unfold StringNotIn, StringLookup in *.
  all: entailer!; simpl in *; try solve [intuition congruence].
  all: apply_sepcon_adjoint; normalize; cancel.
Qed.

Lemma string_literal_strategy15_correctness : string_literal_strategy15.
Proof.
  pre_process_default.
  unfold store_stringLit.
  entailer!.
Qed.

Lemma string_literal_strategy16_correctness : string_literal_strategy16.
Proof.
  pre_process_default.
  unfold store_string.
  entailer!.
Qed.

Lemma string_literal_strategy17_correctness : string_literal_strategy17.
Proof.
  pre_process_default.
  Intros_p H. subst zs2. cancel.
Qed.
