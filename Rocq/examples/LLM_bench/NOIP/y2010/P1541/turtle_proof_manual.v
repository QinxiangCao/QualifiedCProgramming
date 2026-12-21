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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1541 Require Import turtle_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1541 Require Import turtle_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1541.turtle_lib.
Local Open Scope sac.

Lemma proof_of_count_cards_safety_wit_9_split_goal_1 : count_cards_safety_wit_9_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
dump_pre_spatial.
pose proof (PreH11 value ltac:(lia)) as Hcount.
destruct PreH3 as [_ Hfreq].
pose proof (Hfreq value ltac:(lia)).
int_auto.
Qed.

Lemma proof_of_count_cards_safety_wit_9_split_goal_2 : count_cards_safety_wit_9_split_goal_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
dump_pre_spatial.
pose proof (PreH11 value ltac:(lia)) as Hcount.
int_auto.
Qed.

Lemma proof_of_count_cards_safety_wit_9 : count_cards_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_cards_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_count_cards_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_count_cards_entail_wit_1_split_goal_1 : count_cards_entail_wit_1_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_cards_entail_wit_1 : count_cards_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_cards_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_cards_entail_wit_3 : count_cards_entail_wit_3.
Proof.
LLM_pre_process ltac:(lia || int_auto).
assert (Hkind : kind = 4) by lia.
subst kind.
prop_apply_p (IntArray.full_Zlength cards m cards_l).
Intros_p Hlen.
Exists counts_l 4 0.
rewrite IntArray.undef_seg_empty.
sep_apply_l_atomic (IntArray.seg_to_full counts 0 4 counts_l).
replace (counts + 0 * sizeof(INT)) with counts by lia.
replace (4 - 0) with 4 by lia.
split_pure_spatial.
- cancel.
- split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
  dump_pre_spatial.
  intros k Hk.
  pose proof (PreH7 (k-1) ltac:(lia)) as Hzero.
  pose proof (card_frequency_nonnegative__card_counting cards_l k).
  change (CardFrequency (sublist 0 0 cards_l) k) with 0.
  rewrite Hzero; lia.
Qed.

Lemma proof_of_count_cards_entail_wit_4_split_goal_1 : count_cards_entail_wit_4_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
destruct PreH5 as [Hvalid _].
pose proof (Hvalid card ltac:(lia)); lia.
Qed.

Lemma proof_of_count_cards_entail_wit_4_split_goal_2 : count_cards_entail_wit_4_split_goal_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
destruct PreH5 as [Hvalid _].
pose proof (Hvalid card ltac:(lia)); lia.
Qed.

Lemma proof_of_count_cards_entail_wit_4 : count_cards_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_cards_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_count_cards_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_count_cards_entail_wit_5_split_goal_1 : count_cards_entail_wit_5_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
rewrite Zlength_replace_Znth in PreH1.
pose proof (PreH12 k ltac:(lia)) as Hold.
pose proof (card_frequency_prefix_step__card_counting cards_l card k ltac:(lia)) as Hstep.
pose proof (card_frequency_prefix_le__card_counting cards_l (card+1) k ltac:(lia)) as Hle.
rewrite <- PreH9 in Hstep.
destruct (Z.eq_dec k value) as [Heq|Hneq].
- subst k. rewrite Znth_replace_Znth_Same by lia.
  rewrite Z.eqb_refl in Hstep; lia.
- rewrite Znth_replace_Znth_Diff by lia.
  apply Z.eqb_neq in Hneq; rewrite Hneq in Hstep; lia.
Qed.

Lemma proof_of_count_cards_entail_wit_5 : count_cards_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_cards_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_count_cards_return_wit_1_split_goal_1 : count_cards_return_wit_1_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
assert (Hcard : card = Zlength cards_l) by lia.
pose proof (PreH9 k ltac:(lia)) as Hcount.
rewrite Hcard, (sublist_self cards_l (Zlength cards_l) eq_refl) in Hcount.
tauto.
Qed.

Lemma proof_of_count_cards_return_wit_1 : count_cards_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_cards_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_turtle_cell_safety_wit_11_split_goal_1 : turtle_cell_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as [Hs1 [Hs2 [Hs3 [Hca [Hcb [Hcc [Hcd Hsum]]]]]]].
  assert (Hpositive : 0 < a).
  { destruct (Z.eq_dec a 0) as [Hz | Hnz].
    - specialize (PreH12 Hz). lia.
    - lia. }
  specialize (PreH11 Hpositive).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [Ha [Hb [Hc Hd]]].
  specialize (Ha Hpositive).
  destruct Ha as [Hindex Hvalue].
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_11_split_goal_2 : turtle_cell_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_11 : turtle_cell_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_12_split_goal_1 : turtle_cell_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as [Hs1 [Hs2 [Hs3 [Hca [Hcb [Hcc [Hcd Hsum]]]]]]].
  assert (Hpositive : 0 < b).
  { destruct (Z.eq_dec b 0) as [Hz | Hnz].
    - specialize (PreH9 Hz). lia.
    - lia. }
  specialize (PreH8 Hpositive).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [Ha [Hb [Hc Hd]]].
  specialize (Hb Hpositive).
  destruct Hb as [Hindex Hvalue].
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_12_split_goal_2 : turtle_cell_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_12 : turtle_cell_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_13_split_goal_1 : turtle_cell_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as [Hs1 [Hs2 [Hs3 [Hca [Hcb [Hcc [Hcd Hsum]]]]]]].
  assert (Hpositive : 0 < b).
  { destruct (Z.eq_dec b 0) as [Hz | Hnz].
    - specialize (PreH9 Hz). lia.
    - lia. }
  specialize (PreH8 Hpositive).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [Ha [Hb [Hc Hd]]].
  specialize (Hb Hpositive).
  destruct Hb as [Hindex Hvalue].
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_13_split_goal_2 : turtle_cell_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_13 : turtle_cell_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_14_split_goal_1 : turtle_cell_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_14_split_goal_2 : turtle_cell_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_14 : turtle_cell_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_15_split_goal_1 : turtle_cell_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_15_split_goal_2 : turtle_cell_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_15 : turtle_cell_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_16_split_goal_1 : turtle_cell_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_16_split_goal_2 : turtle_cell_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_16 : turtle_cell_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_17_split_goal_1 : turtle_cell_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_17_split_goal_2 : turtle_cell_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in PreH17.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: assert (Hc : 0 < c) by
    (destruct (Z.eq_dec c 0) as [Hz | Hz];
     [pose proof (PreH6 Hz); lia | lia]).
  all: unfold TurtlePredecessorsBounded in PreH21.
  all: destruct PreH21 as [_ [_ [Hpred _]]].
  all: specialize (Hpred Hc).
  all: destruct Hpred as [_ Hbound].
  all: rewrite (PreH5 Hc).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_17 : turtle_cell_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_18_split_goal_1 : turtle_cell_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hd : 0 < d) by
    (destruct (Z.eq_dec d 0); [subst d; specialize (PreH3 eq_refl); lia | lia]).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [_ [_ [_ HdBound]]].
  specialize (HdBound Hd).
  specialize (PreH2 Hd).
  destruct HdBound as [_ Hvalue].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_18_split_goal_2 : turtle_cell_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_18 : turtle_cell_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_19_split_goal_1 : turtle_cell_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hd : 0 < d) by
    (destruct (Z.eq_dec d 0); [subst d; specialize (PreH3 eq_refl); lia | lia]).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [_ [_ [_ HdBound]]].
  specialize (HdBound Hd).
  specialize (PreH2 Hd).
  destruct HdBound as [_ Hvalue].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_19_split_goal_2 : turtle_cell_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_19 : turtle_cell_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_20_split_goal_1 : turtle_cell_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hd : 0 < d) by
    (destruct (Z.eq_dec d 0); [subst d; specialize (PreH3 eq_refl); lia | lia]).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [_ [_ [_ HdBound]]].
  specialize (HdBound Hd).
  specialize (PreH2 Hd).
  destruct HdBound as [_ Hvalue].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_20_split_goal_2 : turtle_cell_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_20 : turtle_cell_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_21_split_goal_1 : turtle_cell_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hd : 0 < d) by
    (destruct (Z.eq_dec d 0); [subst d; specialize (PreH3 eq_refl); lia | lia]).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as [_ [_ [_ HdBound]]].
  specialize (HdBound Hd).
  specialize (PreH2 Hd).
  destruct HdBound as [_ Hvalue].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_21_split_goal_2 : turtle_cell_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_21 : turtle_cell_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_22_split_goal_1 : turtle_cell_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as (? & ? & ? & ? & ? & ? & Hd & Hsum).
  assert (Hpos : 0 < d).
  { destruct (Z.eq_dec d 0) as [Hz | Hnz].
    - specialize (PreH3 Hz). lia.
    - lia. }
  specialize (PreH2 Hpos).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as (_ & _ & _ & Hbound).
  specialize (Hbound Hpos).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_22_split_goal_2 : turtle_cell_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_22 : turtle_cell_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_23_split_goal_1 : turtle_cell_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as (? & ? & ? & ? & ? & ? & Hd & Hsum).
  assert (Hpos : 0 < d).
  { destruct (Z.eq_dec d 0) as [Hz | Hnz].
    - specialize (PreH3 Hz). lia.
    - lia. }
  specialize (PreH2 Hpos).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as (_ & _ & _ & Hbound).
  specialize (Hbound Hpos).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_23_split_goal_2 : turtle_cell_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_23 : turtle_cell_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_24_split_goal_1 : turtle_cell_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as (? & ? & ? & ? & ? & ? & Hd & Hsum).
  assert (Hpos : 0 < d).
  { destruct (Z.eq_dec d 0) as [Hz | Hnz].
    - specialize (PreH3 Hz). lia.
    - lia. }
  specialize (PreH2 Hpos).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as (_ & _ & _ & Hbound).
  specialize (Hbound Hpos).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_24_split_goal_2 : turtle_cell_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_24 : turtle_cell_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_safety_wit_25_split_goal_1 : turtle_cell_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH17.
  destruct PreH17 as (? & ? & ? & ? & ? & ? & Hd & Hsum).
  assert (Hpos : 0 < d).
  { destruct (Z.eq_dec d 0) as [Hz | Hnz].
    - specialize (PreH3 Hz). lia.
    - lia. }
  specialize (PreH2 Hpos).
  unfold TurtlePredecessorsBounded in PreH21.
  destruct PreH21 as (_ & _ & _ & Hbound).
  specialize (Hbound Hpos).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_safety_wit_25_split_goal_2 : turtle_cell_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_turtle_cell_safety_wit_25 : turtle_cell_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_turtle_cell_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_turtle_cell_return_wit_1 : turtle_cell_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH17 as HS.
  unfold TurtleCellShape in HS.
  destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  pose proof (turtle_candidate_maximum__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as HM.
  pose proof (turtle_candidate_bound__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as HB.
  assert (EM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    destruct (Z.max_spec 0 retval) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 retval) retval_2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 retval) retval_2) retval_3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4) as [[? ?]|[? ?]];
    lia. }
  rewrite EM in HM, HB.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_2 : turtle_cell_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH17 as HS.
  unfold TurtleCellShape in HS.
  destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  pose proof (turtle_candidate_maximum__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as HM.
  pose proof (turtle_candidate_bound__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as HB.
  assert (EM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    destruct (Z.max_spec 0 retval) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 retval) retval_2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 retval) retval_2) retval_3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4) as [[? ?]|[? ?]];
    lia. }
  rewrite EM in HM, HB.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_3 : turtle_cell_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH17 as HS.
  unfold TurtleCellShape in HS.
  destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  pose proof (turtle_candidate_maximum__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as HM.
  pose proof (turtle_candidate_bound__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as HB.
  assert (EM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    destruct (Z.max_spec 0 retval) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 retval) retval_2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 retval) retval_2) retval_3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4) as [[? ?]|[? ?]];
    lia. }
  rewrite EM in HM, HB.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_4 : turtle_cell_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH17 as HS.
  unfold TurtleCellShape in HS.
  destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  pose proof (turtle_candidate_maximum__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as HM.
  pose proof (turtle_candidate_bound__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as HB.
  assert (EM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    destruct (Z.max_spec 0 retval) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 retval) retval_2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 retval) retval_2) retval_3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4) as [[? ?]|[? ?]];
    lia. }
  rewrite EM in HM, HB.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_5 : turtle_cell_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH17 as HS.
  unfold TurtleCellShape in HS.
  destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  pose proof (turtle_candidate_maximum__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as HM.
  pose proof (turtle_candidate_bound__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as HB.
  assert (EM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    destruct (Z.max_spec 0 retval) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 retval) retval_2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 retval) retval_2) retval_3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4) as [[? ?]|[? ?]];
    lia. }
  rewrite EM in HM, HB.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_6 : turtle_cell_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH17 as HS.
  unfold TurtleCellShape in HS.
  destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  pose proof (turtle_candidate_maximum__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as HM.
  pose proof (turtle_candidate_bound__cell_returns_a values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as HB.
  assert (EM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    destruct (Z.max_spec 0 retval) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 retval) retval_2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 retval) retval_2) retval_3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4) as [[? ?]|[? ?]];
    lia. }
  rewrite EM in HM, HB.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_7 : turtle_cell_return_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4 score
    PreH17 PreH21 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3
    ltac:(lia)) as Hbound.
  assert (HM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    repeat match goal with |- context [Z.max ?u ?v] =>
      let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; lia. }
  rewrite HM in Hmax, Hbound.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_8 : turtle_cell_return_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4 score
    PreH17 PreH21 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3
    ltac:(lia)) as Hbound.
  assert (HM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_4).
  { clear - PreH1 PreH4 PreH7 PreH10.
    repeat match goal with |- context [Z.max ?u ?v] =>
      let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; lia. }
  rewrite HM in Hmax, Hbound.
  Exists retval_4.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_9 : turtle_cell_return_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4 score
    PreH17 PreH21 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3
    ltac:(lia)) as Hbound.
  assert (HM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_3).
  { clear - PreH1 PreH4 PreH7 PreH10.
    repeat match goal with |- context [Z.max ?u ?v] =>
      let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; lia. }
  rewrite HM in Hmax, Hbound.
  Exists retval_3.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_10 : turtle_cell_return_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4 score
    PreH17 PreH21 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3
    ltac:(lia)) as Hbound.
  assert (HM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_3).
  { clear - PreH1 PreH4 PreH7 PreH10.
    repeat match goal with |- context [Z.max ?u ?v] =>
      let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; lia. }
  rewrite HM in Hmax, Hbound.
  Exists retval_3.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_11 : turtle_cell_return_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_b values
    stride1 stride2 stride3 a b c d
    index retval retval_2 retval_3 retval_4 score
    PreH17 PreH21 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3
    ltac:(lia)) as Hbound.
  assert (HM : Z.max (Z.max (Z.max (Z.max 0 retval) retval_2) retval_3) retval_4 = retval_3).
  { clear - PreH1 PreH4 PreH7 PreH10.
    repeat match goal with |- context [Z.max ?u ?v] =>
      let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; lia. }
  rewrite HM in Hmax, Hbound.
  Exists retval_3.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_12 : turtle_cell_return_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as Hbound.
  rewrite (Z.max_l 0 retval) in Hmax, Hbound by lia.
  rewrite (Z.max_l 0 retval_2) in Hmax, Hbound by lia.
  rewrite (Z.max_r 0 retval_3) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval_3 retval_4) in Hmax, Hbound by lia.
  Exists retval_3.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_13 : turtle_cell_return_wit_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as Hbound.
  rewrite (Z.max_r 0 retval) in Hmax, Hbound by lia.
  rewrite (Z.max_r retval retval_2) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval_2 retval_3) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval_2 retval_4) in Hmax, Hbound by lia.
  Exists retval_2.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_14 : turtle_cell_return_wit_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as Hbound.
  rewrite (Z.max_l 0 retval) in Hmax, Hbound by lia.
  rewrite (Z.max_r 0 retval_2) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval_2 retval_3) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval_2 retval_4) in Hmax, Hbound by lia.
  Exists retval_2.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_15 : turtle_cell_return_wit_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as Hbound.
  rewrite (Z.max_r 0 retval) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval retval_2) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval retval_3) in Hmax, Hbound by lia.
  rewrite (Z.max_l retval retval_4) in Hmax, Hbound by lia.
  Exists retval.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_return_wit_16 : turtle_cell_return_wit_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_candidate_maximum__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    ltac:(unfold TurtleCellShape in PreH17; lia)
    PreH18 PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3) as Hmax.
  pose proof (turtle_candidate_bound__cell_returns_c values
    stride1 stride2 stride3 a b c d index
    retval retval_2 retval_3 retval_4 score PreH17 PreH21
    PreH11 PreH12 PreH8 PreH9 PreH5 PreH6 PreH2 PreH3 ltac:(lia)) as Hbound.
  rewrite (Z.max_l 0 retval) in Hmax, Hbound by lia.
  rewrite (Z.max_l 0 retval_2) in Hmax, Hbound by lia.
  rewrite (Z.max_l 0 retval_3) in Hmax, Hbound by lia.
  rewrite (Z.max_l 0 retval_4) in Hmax, Hbound by lia.
  Exists 0.
  split_pure_spatial.
  - cancel (IntArray.full table total values).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_1 : turtle_cell_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_2 : turtle_cell_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_3 : turtle_cell_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_4 : turtle_cell_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_5 : turtle_cell_partial_solve_wit_1_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intro Hpositive.
  unfold TurtlePredecessorsBounded in PreH31.
  destruct PreH31 as [Ha [Hb [Hc Hd]]].
  specialize (Ha Hpositive).
  destruct Ha as [Hindex Hvalue].
  rewrite <- PreH28.
  exact Hindex.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_1_pure : turtle_cell_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_1_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_1 : turtle_cell_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_2 : turtle_cell_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_3 : turtle_cell_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_4 : turtle_cell_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_5 : turtle_cell_partial_solve_wit_2_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intro Hpositive.
  unfold TurtlePredecessorsBounded in PreH34.
  destruct PreH34 as [Ha [Hb [Hc Hd]]].
  specialize (Hb Hpositive).
  destruct Hb as [Hindex Hvalue].
  rewrite <- PreH31.
  exact Hindex.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_2_pure : turtle_cell_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_2_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_1 : turtle_cell_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_2 : turtle_cell_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_3 : turtle_cell_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_4 : turtle_cell_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_5 : turtle_cell_partial_solve_wit_3_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intro Hpositive.
  unfold TurtlePredecessorsBounded in PreH36.
  destruct PreH36 as [Ha [Hb [Hc Hd]]].
  specialize (Hb Hpositive).
  destruct Hb as [Hindex Hvalue].
  rewrite <- PreH33.
  exact Hindex.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_3_pure : turtle_cell_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_3_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_1 : turtle_cell_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_2 : turtle_cell_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_3 : turtle_cell_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_4 : turtle_cell_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_5 : turtle_cell_partial_solve_wit_4_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtlePredecessorsBounded in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: intros Hc.
  all: match goal with Hc : ?guard, H : ?guard -> _ |- _ => specialize (H Hc) end.
  all: subst index.
  all: tauto.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_4_pure : turtle_cell_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_4_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_1 : turtle_cell_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_2 : turtle_cell_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_3 : turtle_cell_partial_solve_wit_5_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_4 : turtle_cell_partial_solve_wit_5_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_5 : turtle_cell_partial_solve_wit_5_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtlePredecessorsBounded in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: intros Hc.
  all: match goal with Hc : ?guard, H : ?guard -> _ |- _ => specialize (H Hc) end.
  all: subst index.
  all: tauto.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_5_pure : turtle_cell_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_5_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_1 : turtle_cell_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_2 : turtle_cell_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_3 : turtle_cell_partial_solve_wit_6_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_4 : turtle_cell_partial_solve_wit_6_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_5 : turtle_cell_partial_solve_wit_6_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtlePredecessorsBounded in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: intros Hc.
  all: match goal with Hc : ?guard, H : ?guard -> _ |- _ => specialize (H Hc) end.
  all: subst index.
  all: tauto.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_6_pure : turtle_cell_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_6_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_1 : turtle_cell_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_2 : turtle_cell_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_3 : turtle_cell_partial_solve_wit_7_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_4 : turtle_cell_partial_solve_wit_7_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtleCellShape in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_5 : turtle_cell_partial_solve_wit_7_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold TurtlePredecessorsBounded in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: dump_pre_spatial.
  all: intros Hc.
  all: match goal with Hc : ?guard, H : ?guard -> _ |- _ => specialize (H Hc) end.
  all: subst index.
  all: tauto.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_7_pure : turtle_cell_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_3.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_4.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_7_pure_split_goal_5.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_8_pure_split_goal_1 : turtle_cell_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_8_pure_split_goal_2 : turtle_cell_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_8_pure_split_goal_3 : turtle_cell_partial_solve_wit_8_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  intros Hd.
  match goal with H : 0 < d -> _ |- _ => specialize (H Hd) end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_8_pure : turtle_cell_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_8_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_8_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_9_pure_split_goal_1 : turtle_cell_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_9_pure_split_goal_2 : turtle_cell_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_9_pure_split_goal_3 : turtle_cell_partial_solve_wit_9_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  intros Hd.
  match goal with H : 0 < d -> _ |- _ => specialize (H Hd) end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_9_pure : turtle_cell_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_9_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_9_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_10_pure_split_goal_1 : turtle_cell_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_10_pure_split_goal_2 : turtle_cell_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_10_pure_split_goal_3 : turtle_cell_partial_solve_wit_10_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  intros Hd.
  match goal with H : 0 < d -> _ |- _ => specialize (H Hd) end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_10_pure : turtle_cell_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_10_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_10_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_11_pure_split_goal_1 : turtle_cell_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_11_pure_split_goal_2 : turtle_cell_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_11_pure_split_goal_3 : turtle_cell_partial_solve_wit_11_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  intros Hd.
  match goal with H : 0 < d -> _ |- _ => specialize (H Hd) end.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_11_pure : turtle_cell_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_11_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_11_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_12_pure_split_goal_1 : turtle_cell_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_12_pure_split_goal_2 : turtle_cell_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_12_pure_split_goal_3 : turtle_cell_partial_solve_wit_12_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in PreH42.
  destruct PreH42 as (_ & _ & _ & Hbound).
  dump_pre_spatial.
  intros Hpos.
  specialize (Hbound Hpos).
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_12_pure : turtle_cell_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_12_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_12_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_13_pure_split_goal_1 : turtle_cell_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_13_pure_split_goal_2 : turtle_cell_partial_solve_wit_13_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_13_pure_split_goal_3 : turtle_cell_partial_solve_wit_13_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in PreH42.
  destruct PreH42 as (_ & _ & _ & Hbound).
  dump_pre_spatial.
  intros Hpos.
  specialize (Hbound Hpos).
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_13_pure : turtle_cell_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_13_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_13_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_13_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_14_pure_split_goal_1 : turtle_cell_partial_solve_wit_14_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_14_pure_split_goal_2 : turtle_cell_partial_solve_wit_14_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_14_pure_split_goal_3 : turtle_cell_partial_solve_wit_14_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in PreH42.
  destruct PreH42 as (_ & _ & _ & Hbound).
  dump_pre_spatial.
  intros Hpos.
  specialize (Hbound Hpos).
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_14_pure : turtle_cell_partial_solve_wit_14_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_14_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_14_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_14_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_15_pure_split_goal_1 : turtle_cell_partial_solve_wit_15_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_15_pure_split_goal_2 : turtle_cell_partial_solve_wit_15_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape in PreH38.
  destruct PreH38 as (? & ? & ? & ? & ? & ? & Hd & ?).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_15_pure_split_goal_3 : turtle_cell_partial_solve_wit_15_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtlePredecessorsBounded in PreH42.
  destruct PreH42 as (_ & _ & _ & Hbound).
  dump_pre_spatial.
  intros Hpos.
  specialize (Hbound Hpos).
  lia.
Qed.

Lemma proof_of_turtle_cell_partial_solve_wit_15_pure : turtle_cell_partial_solve_wit_15_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_15_pure_split_goal_1.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_15_pure_split_goal_2.
  - Goal_apply proof_of_turtle_cell_partial_solve_wit_15_pure_split_goal_3.
Qed.

Lemma proof_of_turtle_chess_safety_wit_1_split_goal_1 : turtle_chess_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_1_split_goal_2 : turtle_chess_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_1 : turtle_chess_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_3_split_goal_1 : turtle_chess_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_3_split_goal_2 : turtle_chess_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_3 : turtle_chess_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_4_split_goal_1 : turtle_chess_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_4_split_goal_2 : turtle_chess_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_4 : turtle_chess_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_6_split_goal_1 : turtle_chess_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_6_split_goal_2 : turtle_chess_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_6 : turtle_chess_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_7_split_goal_1 : turtle_chess_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_7_split_goal_2 : turtle_chess_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_7 : turtle_chess_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_9_split_goal_1 : turtle_chess_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_9_split_goal_2 : turtle_chess_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_9 : turtle_chess_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_10_split_goal_1 : turtle_chess_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_10_split_goal_2 : turtle_chess_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH1) as B.

  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_10 : turtle_chess_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_17_split_goal_1 : turtle_chess_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_17_split_goal_2 : turtle_chess_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_17 : turtle_chess_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_18_split_goal_1 : turtle_chess_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_18_split_goal_2 : turtle_chess_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_18 : turtle_chess_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_19_split_goal_1 : turtle_chess_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_19_split_goal_2 : turtle_chess_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_19 : turtle_chess_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_20_split_goal_1 : turtle_chess_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_20_split_goal_2 : turtle_chess_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_20 : turtle_chess_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_22_split_goal_1 : turtle_chess_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_22_split_goal_2 : turtle_chess_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_22 : turtle_chess_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_23_split_goal_1 : turtle_chess_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_23_split_goal_2 : turtle_chess_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_23 : turtle_chess_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_24_split_goal_1 : turtle_chess_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_24_split_goal_2 : turtle_chess_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_24 : turtle_chess_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_26_split_goal_1 : turtle_chess_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_26_split_goal_2 : turtle_chess_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold TurtleInstance, TurtleLayout in *; intuition (lia || int_auto)).
Qed.

Lemma proof_of_turtle_chess_safety_wit_26 : turtle_chess_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_28_split_goal_1 : turtle_chess_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_28_split_goal_2 : turtle_chess_safety_wit_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_28 : turtle_chess_safety_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_28_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_28_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_29_split_goal_1 : turtle_chess_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_29_split_goal_2 : turtle_chess_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_29 : turtle_chess_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_30_split_goal_1 : turtle_chess_safety_wit_30_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_30_split_goal_2 : turtle_chess_safety_wit_30_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_30 : turtle_chess_safety_wit_30.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_30_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_30_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_31_split_goal_1 : turtle_chess_safety_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_31_split_goal_2 : turtle_chess_safety_wit_31_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_31 : turtle_chess_safety_wit_31.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_31_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_31_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_safety_wit_32_split_goal_1 : turtle_chess_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_32_split_goal_2 : turtle_chess_safety_wit_32_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH7.
  unfold TurtleInstance in PreH1.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_safety_wit_32 : turtle_chess_safety_wit_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_safety_wit_32_split_goal_1.
  - Goal_apply proof_of_turtle_chess_safety_wit_32_split_goal_2.
Qed.

Lemma proof_of_turtle_chess_entail_wit_1_split_goal_1 : turtle_chess_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH2) as B.
  lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_1_split_goal_2 : turtle_chess_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH2) as B.
  lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_1_split_goal_3 : turtle_chess_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH2) as B.
  lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_1_split_goal_4 : turtle_chess_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_layout_bounds__layout_initialization _ _ _ _ _ _ PreH2) as B.
  unfold TurtleLayout. intuition lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_1 : turtle_chess_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_turtle_chess_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_turtle_chess_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_turtle_chess_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_turtle_chess_entail_wit_3 : turtle_chess_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : index = total) by lia.
  subst index.
  assert (Hp : TurtleTablePrefix board_l values c1 c2 c3 c4 0).
  { unfold TurtleTablePrefix. intros a b c d Ha Hb Hc Hd Hi.
    cbn zeta in Hi.
    assert (Hnonneg : 0 <= ((a*(c2+1)+b)*(c3+1)+c)*(c4+1)+d).
    { repeat first [apply Z.add_nonneg_nonneg | apply Z.mul_nonneg_nonneg | lia]. }
    lia. }
  rewrite IntArray.undef_seg_empty.
  Exists values total stride3 stride2 stride1 0.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full table 0 total values).
    cbn [Z.mul]. rewrite Z.add_0_r, Z.sub_0_r.
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_4_split_goal_1 : turtle_chess_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply turtle_predecessor_bounds__mixed_radix; eauto.
  eapply turtle_mixed_radix_decode__mixed_radix; eauto; lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_4_split_goal_2 : turtle_chess_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_mixed_radix_decode__mixed_radix board_l n
    c1 c2 c3 c4 stride1 stride2 stride3 total index
    PreH4 PreH5 ltac:(lia)) as HC.
  unfold TurtleCoordinates in HC. tauto.
Qed.

Lemma proof_of_turtle_chess_entail_wit_4_split_goal_3 : turtle_chess_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (turtle_mixed_radix_decode__mixed_radix board_l n
    c1 c2 c3 c4 stride1 stride2 stride3 total index
    PreH4 PreH5 ltac:(lia)) as HC.
  unfold TurtleCoordinates in HC. tauto.
Qed.

Lemma proof_of_turtle_chess_entail_wit_4_split_goal_4 : turtle_chess_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply turtle_mixed_radix_decode__mixed_radix; eauto; lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_4 : turtle_chess_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_turtle_chess_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_turtle_chess_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_turtle_chess_entail_wit_4_split_goal_4.
Qed.

Lemma proof_of_turtle_chess_entail_wit_5_split_goal_1 : turtle_chess_entail_wit_5_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 eapply turtle_prefix_update__dp_step; eauto; lia.
Qed.

Lemma proof_of_turtle_chess_entail_wit_5 : turtle_chess_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_turtle_chess_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_turtle_chess_return_wit_1 : turtle_chess_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : index = total) by lia.
  assert (Htotal : total = (c1+1)*((c2+1)*((c3+1)*(c4+1)))).
  { unfold TurtleLayout in PreH3. destruct PreH3 as [Hs3 [Hs2 [Hs1 [Ht Hrest]]]].
    subst. reflexivity. }
  assert (Hlast : ((c1*(c2+1)+c2)*(c3+1)+c3)*(c4+1)+c4 = total-1).
  { rewrite Htotal. ring. }
  assert (Hopt : TurtleOptimal board_l c1 c2 c3 c4 (Znth (total-1) values 0)).
  { unfold TurtleInstance in PreH2.
    destruct PreH2 as [Hn [H1 [H2 [H3 [H4 Hrest]]]]].
    unfold TurtleTablePrefix in PreH8.
    specialize (PreH8 c1 c2 c3 c4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    cbn zeta in PreH8. rewrite Hlast in PreH8.
    apply (proj1 (PreH8 ltac:(lia))). }
  Exists values.
  rewrite <- Htotal.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. exact Hopt.
Qed.

Lemma proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_1 : turtle_chess_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCellShape.
  unfold TurtleCoordinates in PreH39.
  unfold TurtleInstance in PreH33.
  unfold TurtleLayout in PreH34.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  repeat split; lia.
Qed.

Lemma proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_2 : turtle_chess_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleCoordinates in PreH39.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_3 : turtle_chess_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleInstance in PreH33.
  destruct PreH33 as [Hn [Hc1 [Hc2 [Hc3 [Hc4 [Hsum [Hendpoint Hscore]]]]]]].
  specialize (Hscore (a+2*b+3*c+4*d) ltac:(lia)).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_4 : turtle_chess_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TurtleInstance in PreH33.
  destruct PreH33 as [Hn [Hc1 [Hc2 [Hc3 [Hc4 [Hsum [Hendpoint Hscore]]]]]]].
  specialize (Hscore (a+2*b+3*c+4*d) ltac:(lia)).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_turtle_chess_partial_solve_wit_3_pure : turtle_chess_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_turtle_chess_partial_solve_wit_3_pure_split_goal_4.
Qed.

Lemma proof_of_count_cards_entail_wit_2_split_goal_1 : count_cards_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct (Z_lt_dec i kind).
  - rewrite app_Znth1 by lia. apply PreH9. lia.
  - assert (i = kind) by lia. subst i.
    rewrite app_Znth2 by lia.
    replace (kind - Zlength counts_l) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_count_cards_entail_wit_2 : count_cards_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_cards_entail_wit_2_split_goal_1.
Qed.
