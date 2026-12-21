Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1540 Require Import translation_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1540 Require Import translation_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1540.translation_lib.
Local Open Scope sac.

Lemma proof_of_machine_translation_entail_wit_1 : machine_translation_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) 0 0 0.
  rewrite (Zsublist_nil article 0 0) by lia.
  unfold FIFOCache, FIFOLookups, FIFOAfter; simpl.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg history n).
    rewrite IntArray.seg_empty.
    cancel.
    unfold derivable1, andp, coq_prop; auto.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_2 : machine_translation_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists inserted position (Znth position article 0) head head tail 0.
  rewrite (Zsublist_nil inserted head head) by lia.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_3_1 : machine_translation_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength history 0 tail inserted).
  Intros_p Hlen.
  assert (Hmem : In word (sublist head (scan + 1) inserted)).
  { apply (proj2 (scan_membership_step__scan_preservation inserted head scan word ltac:(lia) ltac:(lia))).
    right. replace (scan - 0) with scan in PreH1 by lia.
    symmetry. exact PreH1. }
  Right.
  Exists inserted position word head (scan + 1) tail 1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_3_2 : machine_translation_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength history 0 tail inserted).
  Intros_p Hlen.
  assert (Hmem : In word (sublist head (scan + 1) inserted)).
  { apply (proj2 (scan_membership_step__scan_preservation inserted head scan word ltac:(lia) ltac:(lia))).
    left. exact PreH18. }
  Right.
  Exists inserted position word head (scan + 1) tail 1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_3_3 : machine_translation_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength history 0 tail inserted).
  Intros_p Hlen.
  assert (Hnotmem : ~ In word (sublist head (scan + 1) inserted)).
  { intros Hin.
    apply (proj1 (scan_membership_step__scan_preservation inserted head scan word ltac:(lia) ltac:(lia))) in Hin.
    destruct Hin as [Hin | Heq].
    - exact (PreH18 Hin).
    - replace (scan - 0) with scan in PreH1 by lia. congruence. }
  Left.
  Exists inserted position word head (scan + 1) tail found.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_3_4 : machine_translation_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength history 0 tail inserted).
  Intros_p Hlen.
  assert (Hmem : In word (sublist head (scan + 1) inserted)).
  { apply (proj2 (scan_membership_step__scan_preservation inserted head scan word ltac:(lia) ltac:(lia))).
    left. exact PreH18. }
  Right.
  Exists inserted position word head (scan + 1) tail found.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_4_1 : machine_translation_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength words n article).
  Intros_p Harticle.
  prop_apply_p (IntArray.seg_Zlength history 0 (tail+1) (inserted ++ (word::nil))).
  Intros_p Hinserted.
  rewrite Zlength_app_cons in Hinserted.
  assert (Hlen : Zlength inserted = tail) by lia.
  assert (Hscan : scan = tail) by lia.
  rewrite Hscan in PreH19.
  assert (Hprefix : sublist 0 (position+1) article = sublist 0 position article ++ (word::nil)).
  { rewrite fifo_prefix_snoc__fifo_transitions by lia. rewrite <- PreH10. reflexivity. }
  assert (Hstep : FIFOAfter capacity (sublist 0 (position+1) article) =
    (sublist (head+1) (tail+1) (inserted++(word::nil)), tail+1)).
  { rewrite Hprefix, FIFOAfter_snoc__fifo_transitions.
    rewrite (FIFOAfter_pair__fifo_transitions capacity (sublist 0 position article)).
    rewrite <- PreH16, <- PreH17.
    unfold FIFOAccess.
    destruct (in_dec Z.eq_dec word (sublist head tail inserted)); [contradiction|].
    rewrite Zlength_sublist by lia.
    assert (Hfull : Z.ltb (tail-head) capacity = false) by (apply Z.ltb_ge; lia).
    rewrite Hfull.
    rewrite <- (Zlength_sublist head tail inserted) by lia.
    rewrite fifo_window_drop__fifo_transitions by lia.
    replace (tail+1) with (Zlength inserted+1) by lia.
    rewrite fifo_window_append__fifo_transitions by lia.
    rewrite Hlen. reflexivity. }
  assert (Hcache : sublist (head+1) (tail+1) (inserted++(word::nil)) =
    FIFOCache capacity (sublist 0 (position+1) article)).
  { unfold FIFOCache. rewrite Hstep. reflexivity. }
  assert (Hcount : tail+1 = FIFOLookups capacity (sublist 0 (position+1) article)).
  { unfold FIFOLookups. rewrite Hstep. reflexivity. }
  Exists (inserted++(word::nil)) (position+1) (head+1) (tail+1).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_4_2 : machine_translation_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength words n article).
  Intros_p Harticle.
  prop_apply_p (IntArray.seg_Zlength history 0 (tail+1) (inserted ++ (word::nil))).
  Intros_p Hinserted.
  rewrite Zlength_app_cons in Hinserted.
  assert (Hlen : Zlength inserted = tail) by lia.
  assert (Hscan : scan = tail) by lia.
  rewrite Hscan in PreH19.
  assert (Hprefix : sublist 0 (position+1) article = sublist 0 position article ++ (word::nil)).
  { rewrite fifo_prefix_snoc__fifo_transitions by lia. rewrite <- PreH10. reflexivity. }
  assert (Hstep : FIFOAfter capacity (sublist 0 (position+1) article) =
    (sublist head (tail+1) (inserted++(word::nil)), tail+1)).
  { rewrite Hprefix, FIFOAfter_snoc__fifo_transitions.
    rewrite (FIFOAfter_pair__fifo_transitions capacity (sublist 0 position article)).
    rewrite <- PreH16, <- PreH17.
    unfold FIFOAccess.
    destruct (in_dec Z.eq_dec word (sublist head tail inserted)); [contradiction|].
    rewrite Zlength_sublist by lia.
    assert (Hnonfull : Z.ltb (tail-head) capacity = true) by (apply Z.ltb_lt; lia).
    rewrite Hnonfull.
    replace (tail+1) with (Zlength inserted+1) by lia.
    rewrite fifo_window_append__fifo_transitions by lia.
    rewrite Hlen. reflexivity. }
  assert (Hcache : sublist head (tail+1) (inserted++(word::nil)) =
    FIFOCache capacity (sublist 0 (position+1) article)).
  { unfold FIFOCache. rewrite Hstep. reflexivity. }
  assert (Hcount : tail+1 = FIFOLookups capacity (sublist 0 (position+1) article)).
  { unfold FIFOLookups. rewrite Hstep. reflexivity. }
  Exists (inserted++(word::nil)) (position+1) head (tail+1).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_entail_wit_4_3 : machine_translation_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength words n article).
  Intros_p Harticle.
  assert (Hscan : scan = tail) by lia.
  rewrite Hscan in PreH18.
  assert (Hprefix : sublist 0 (position+1) article = sublist 0 position article ++ (word::nil)).
  { rewrite fifo_prefix_snoc__fifo_transitions by lia. rewrite <- PreH9. reflexivity. }
  assert (Hstep : FIFOAfter capacity (sublist 0 (position+1) article) =
    (sublist head tail inserted, tail)).
  { rewrite Hprefix, FIFOAfter_snoc__fifo_transitions.
    rewrite (FIFOAfter_pair__fifo_transitions capacity (sublist 0 position article)).
    rewrite <- PreH15, <- PreH16.
    unfold FIFOAccess.
    destruct (in_dec Z.eq_dec word (sublist head tail inserted)); [reflexivity|contradiction]. }
  assert (Hcache : sublist head tail inserted =
    FIFOCache capacity (sublist 0 (position+1) article)).
  { unfold FIFOCache. rewrite Hstep. reflexivity. }
  assert (Hcount : tail = FIFOLookups capacity (sublist 0 (position+1) article)).
  { unfold FIFOLookups. rewrite Hstep. reflexivity. }
  Exists inserted (position+1) head tail.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_machine_translation_return_wit_1_split_goal_1 : machine_translation_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hposition : position = n) by lia.
  rewrite Hposition, <- PreH2, sublist_self in PreH15 by reflexivity.
  exact PreH15.
Qed.

Lemma proof_of_machine_translation_return_wit_1 : machine_translation_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_machine_translation_return_wit_1_split_goal_1.
Qed.
