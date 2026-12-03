Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_cmp_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_cmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpz_cmp_safety_wit_5 : mpz_cmp_safety_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_compact_range UINT_MOD aptr (Zabs za) (- asize)).
  Intros.
  match goal with
  | H : 0 <= - asize <= _ |- _ =>
      change Int.max_unsigned with 4294967295 in H;
      assert (4294967295 / 4 + 1 = 1073741824) as Hcalc by reflexivity;
      rewrite Hcalc in H
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_cmp_entail_wit_2_split_goal_spatial :
  mpz_cmp_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs a_size) with a_size by lia.
  replace (Zabs b_size) with a_size by lia.
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) a_size).
  cancel (UIntArray.undef_seg aptr a_size acap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) a_size).
  cancel (UIntArray.undef_seg bptr a_size bcap).
Qed.

Lemma proof_of_mpz_cmp_entail_wit_2 : mpz_cmp_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_cmp_entail_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_mpz_cmp_entail_wit_3_split_goal_spatial :
  mpz_cmp_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs a_size) with (- a_size) by lia.
  replace (Zabs b_size) with (- a_size) by lia.
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) (- a_size)).
  cancel (UIntArray.undef_seg aptr (- a_size) acap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) (- a_size)).
  cancel (UIntArray.undef_seg bptr (- a_size) bcap).
Qed.

Lemma proof_of_mpz_cmp_entail_wit_3 : mpz_cmp_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_cmp_entail_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_mpz_cmp_return_wit_1_split_goal_1 :
  mpz_cmp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (za < 0) by (unfold same_sign in PreH5; lia).
  assert (zb < 0) by (unfold same_sign in PreH7; lia).
  rewrite Z.abs_neq in PreH1 by lia.
  rewrite Z.abs_neq in PreH1 by lia.
  entailer!.
Qed.

Lemma proof_of_mpz_cmp_return_wit_1_split_goal_spatial :
  mpz_cmp_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs asize) with (- asize) by lia.
  replace (Zabs bsize) with (- asize) by lia.
  cancel (UIntArray.undef_seg bptr (- asize) bcap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) (- asize)).
  cancel (UIntArray.undef_seg aptr (- asize) acap).
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) (- asize)).
Qed.

Lemma proof_of_mpz_cmp_return_wit_1 : mpz_cmp_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_cmp_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_mpz_cmp_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_mpz_cmp_return_wit_2_split_goal_1 :
  mpz_cmp_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (za < 0) by (unfold same_sign in PreH5; lia).
  assert (zb < 0) by (unfold same_sign in PreH7; lia).
  rewrite Z.abs_neq in PreH1 by lia.
  rewrite Z.abs_neq in PreH1 by lia.
  entailer!.
Qed.

Lemma proof_of_mpz_cmp_return_wit_2_split_goal_spatial :
  mpz_cmp_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs asize) with (- asize) by lia.
  replace (Zabs bsize) with (- asize) by lia.
  cancel (UIntArray.undef_seg bptr (- asize) bcap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) (- asize)).
  cancel (UIntArray.undef_seg aptr (- asize) acap).
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) (- asize)).
Qed.

Lemma proof_of_mpz_cmp_return_wit_2 : mpz_cmp_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_cmp_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_mpz_cmp_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_mpz_cmp_return_wit_3_split_goal_1 :
  mpz_cmp_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (za < 0) by (unfold same_sign in PreH5; lia).
  assert (zb < 0) by (unfold same_sign in PreH7; lia).
  rewrite Z.abs_neq in PreH1 by lia.
  rewrite Z.abs_neq in PreH1 by lia.
  entailer!.
Qed.

Lemma proof_of_mpz_cmp_return_wit_3_split_goal_spatial :
  mpz_cmp_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs asize) with (- asize) by lia.
  replace (Zabs bsize) with (- asize) by lia.
  cancel (UIntArray.undef_seg bptr (- asize) bcap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) (- asize)).
  cancel (UIntArray.undef_seg aptr (- asize) acap).
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) (- asize)).
Qed.

Lemma proof_of_mpz_cmp_return_wit_3 : mpz_cmp_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_cmp_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_mpz_cmp_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_mpz_cmp_return_wit_4_split_goal_1 :
  mpz_cmp_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (0 <= za) by (unfold same_sign in PreH5; lia).
  assert (0 <= zb) by (unfold same_sign in PreH7; lia).
  rewrite Z.abs_eq in PreH1 by lia.
  rewrite Z.abs_eq in PreH1 by lia.
  entailer!.
Qed.

Lemma proof_of_mpz_cmp_return_wit_4_split_goal_spatial :
  mpz_cmp_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs asize) with asize by lia.
  replace (Zabs bsize) with asize by lia.
  cancel (UIntArray.undef_seg bptr asize bcap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) asize).
  cancel (UIntArray.undef_seg aptr asize acap).
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) asize).
Qed.

Lemma proof_of_mpz_cmp_return_wit_4 : mpz_cmp_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_cmp_return_wit_4_split_goal_spatial.
  - Goal_apply proof_of_mpz_cmp_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_mpz_cmp_return_wit_5_split_goal_1 :
  mpz_cmp_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (0 <= za) by (unfold same_sign in PreH5; lia).
  assert (0 <= zb) by (unfold same_sign in PreH7; lia).
  rewrite Z.abs_eq in PreH1 by lia.
  rewrite Z.abs_eq in PreH1 by lia.
  entailer!.
Qed.

Lemma proof_of_mpz_cmp_return_wit_5_split_goal_spatial :
  mpz_cmp_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs asize) with asize by lia.
  replace (Zabs bsize) with asize by lia.
  cancel (UIntArray.undef_seg bptr asize bcap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) asize).
  cancel (UIntArray.undef_seg aptr asize acap).
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) asize).
Qed.

Lemma proof_of_mpz_cmp_return_wit_5 : mpz_cmp_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_cmp_return_wit_5_split_goal_spatial.
  - Goal_apply proof_of_mpz_cmp_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_mpz_cmp_return_wit_6_split_goal_1 :
  mpz_cmp_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (0 <= za) by (unfold same_sign in PreH5; lia).
  assert (0 <= zb) by (unfold same_sign in PreH7; lia).
  rewrite Z.abs_eq in PreH1 by lia.
  rewrite Z.abs_eq in PreH1 by lia.
  entailer!.
Qed.

Lemma proof_of_mpz_cmp_return_wit_6_split_goal_spatial :
  mpz_cmp_return_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Zabs asize) with asize by lia.
  replace (Zabs bsize) with asize by lia.
  cancel (UIntArray.undef_seg bptr asize bcap).
  cancel (mpd_store_Z_compact UINT_MOD bptr (Zabs zb) asize).
  cancel (UIntArray.undef_seg aptr asize acap).
  cancel (mpd_store_Z_compact UINT_MOD aptr (Zabs za) asize).
Qed.

Lemma proof_of_mpz_cmp_return_wit_6 : mpz_cmp_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_cmp_return_wit_6_split_goal_spatial.
  - Goal_apply proof_of_mpz_cmp_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_mpz_cmp_return_wit_7 : mpz_cmp_return_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z aptr (Zabs za) (Zabs a_size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z bptr (Zabs zb) (Zabs b_size)).
  Intros.
  assert (za < zb).
  {
    eapply same_sign_compact_size_lt_value_lt; eauto.
  }
  unfold store_Z.
  Exists aptr a_size acap bptr b_size bcap.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_cmp_return_wit_8 : mpz_cmp_return_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z aptr (Zabs za) (Zabs a_size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z bptr (Zabs zb) (Zabs b_size)).
  Intros.
  assert (zb < za).
  {
    eapply same_sign_compact_size_lt_value_lt; eauto; lia.
  }
  unfold store_Z.
  Exists aptr a_size acap bptr b_size bcap.
  LLM_pre_process ltac:(int_auto).
Qed.
