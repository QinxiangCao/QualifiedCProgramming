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
From SimpleC.EE.LLM_bench.NOIP.y2008.P1006 Require Import notes_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1006 Require Import notes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1006.notes_lib.
Local Open Scope sac.

Lemma proof_of_note_max_return_wit_1 : note_max_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z.eq_dec a b) as [Heq | Hneq].
  - Left. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; lia.
  - Right. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_note_value_safety_wit_184_split_goal_1 : note_value_safety_wit_184_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_184_split_goal_2 : note_value_safety_wit_184_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_184 : note_value_safety_wit_184.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_safety_wit_184_split_goal_1.
  - Goal_apply proof_of_note_value_safety_wit_184_split_goal_2.
Qed.

Lemma proof_of_note_value_safety_wit_185_split_goal_1 : note_value_safety_wit_185_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_185_split_goal_2 : note_value_safety_wit_185_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_185 : note_value_safety_wit_185.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_safety_wit_185_split_goal_1.
  - Goal_apply proof_of_note_value_safety_wit_185_split_goal_2.
Qed.

Lemma proof_of_note_value_safety_wit_190_split_goal_1 : note_value_safety_wit_190_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_190_split_goal_2 : note_value_safety_wit_190_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_190 : note_value_safety_wit_190.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_safety_wit_190_split_goal_1.
  - Goal_apply proof_of_note_value_safety_wit_190_split_goal_2.
Qed.

Lemma proof_of_note_value_safety_wit_191_split_goal_1 : note_value_safety_wit_191_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_191_split_goal_2 : note_value_safety_wit_191_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(repeat split; assumption)) as Hw1.
  pose proof (PreH28 r2 c2 ltac:(repeat split; assumption)) as Hw2.
  dump_pre_spatial. clear - PreH1 PreH3 PreH5 PreH7 PreH25 Hw1 Hw2. lia.
Qed.

Lemma proof_of_note_value_safety_wit_191 : note_value_safety_wit_191.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_safety_wit_191_split_goal_1.
  - Goal_apply proof_of_note_value_safety_wit_191_split_goal_2.
Qed.

Lemma proof_of_note_value_entail_wit_1_1_split_goal_1 : note_value_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hs : 0 <= t-1 <= m+n-2) by lia.
  assert (Hx : 0 <= r1-1 < m) by lia.
  assert (Hy : 0 <= r2-1 < m) by lia.
  replace ((t-1)*m*m+(r1-1)*m+r2-1)
    with (((t-1)*m+(r1-1))*m+(r2-1)) by ring.
  exact (notes_flat_capacity__capacity_entry m n (t-1)
    (r1-1) (r2-1) PreH6 PreH8 Hs Hx Hy).
Qed.

Lemma proof_of_note_value_entail_wit_1_1_split_goal_2 : note_value_entail_wit_1_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hs : 0 <= t-1 <= m+n-2) by lia.
  assert (Hx : 0 <= r1 < m) by lia.
  assert (Hy : 0 <= r2-1 < m) by lia.
  replace ((t-1)*m*m+r1*m+r2-1)
    with (((t-1)*m+r1)*m+(r2-1)) by ring.
  exact (notes_flat_capacity__capacity_entry m n (t-1)
    r1 (r2-1) PreH6 PreH8 Hs Hx Hy).
Qed.

Lemma proof_of_note_value_entail_wit_1_1_split_goal_3 : note_value_entail_wit_1_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hs : 0 <= t-1 <= m+n-2) by lia.
  assert (Hx : 0 <= r1-1 < m) by lia.
  assert (Hy : 0 <= r2 < m) by lia.
  replace ((t-1)*m*m+(r1-1)*m+r2)
    with (((t-1)*m+(r1-1))*m+r2) by ring.
  exact (notes_flat_capacity__capacity_entry m n (t-1)
    (r1-1) r2 PreH6 PreH8 Hs Hx Hy).
Qed.

Lemma proof_of_note_value_entail_wit_1_1_split_goal_4 : note_value_entail_wit_1_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hs : 0 <= t-1 <= m+n-2) by lia.
  assert (Hx : 0 <= r1 < m) by lia.
  assert (Hy : 0 <= r2 < m) by lia.
  replace ((t-1)*m*m+r1*m+r2)
    with (((t-1)*m+r1)*m+r2) by ring.
  exact (proj2 (notes_flat_capacity__capacity_entry m n (t-1)
    r1 r2 PreH6 PreH8 Hs Hx Hy)).
Qed.

Lemma proof_of_note_value_entail_wit_1_1 : note_value_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_1_1_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_1_1_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_1_1_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_1_1_split_goal_4.
Qed.

Lemma proof_of_note_value_entail_wit_1_2_split_goal_1 : note_value_entail_wit_1_2_split_goal_1.
Proof.
    LLM_pre_process ltac:(idtac).
  pose proof (notes_flat_capacity__capacity_entry m n (m+n-2-1)
    (r1-1) (r1-1) PreH7 PreH9 ltac:(lia) ltac:(lia) ltac:(lia)) as Hcapacity.
  replace (((m+n-2-1)*m+(r1-1))*m+(r1-1))
    with ((m+n-2-1)*m*m+(r1-1)*m+(r1-1)) in Hcapacity by ring.
  clear - Hcapacity. nia.
Qed.

Lemma proof_of_note_value_entail_wit_1_2_split_goal_2 : note_value_entail_wit_1_2_split_goal_2.
Proof.
    LLM_pre_process ltac:(idtac).
  pose proof (notes_flat_capacity__capacity_entry m n (m+n-2-1)
    r1 (r1-1) PreH7 PreH9 ltac:(lia) ltac:(lia) ltac:(lia)) as Hcapacity.
  replace (((m+n-2-1)*m+r1)*m+(r1-1))
    with ((m+n-2-1)*m*m+r1*m+(r1-1)) in Hcapacity by ring.
  clear - Hcapacity. nia.
Qed.

Lemma proof_of_note_value_entail_wit_1_2_split_goal_3 : note_value_entail_wit_1_2_split_goal_3.
Proof.
    LLM_pre_process ltac:(idtac).
  pose proof (notes_flat_capacity__capacity_entry m n (m+n-2-1)
    (r1-1) r1 PreH7 PreH9 ltac:(lia) ltac:(lia) ltac:(lia)) as Hcapacity.
  replace (((m+n-2-1)*m+(r1-1))*m+r1)
    with ((m+n-2-1)*m*m+(r1-1)*m+r1) in Hcapacity by ring.
  clear - Hcapacity. nia.
Qed.

Lemma proof_of_note_value_entail_wit_1_2_split_goal_4 : note_value_entail_wit_1_2_split_goal_4.
Proof.
    LLM_pre_process ltac:(idtac).
  pose proof (notes_flat_capacity__capacity_entry m n (m+n-2-1)
    r1 r1 PreH7 PreH9 ltac:(lia) ltac:(lia) ltac:(lia)) as Hcapacity.
  replace (((m+n-2-1)*m+r1)*m+r1)
    with ((m+n-2-1)*m*m+r1*m+r1) in Hcapacity by ring.
  clear - Hcapacity. nia.
Qed.

Lemma proof_of_note_value_entail_wit_1_2 : note_value_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_1_2_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_1_2_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_1_2_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_1_2_split_goal_4.
Qed.

Lemma proof_of_note_value_entail_wit_2_1_split_goal_1 : note_value_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ r1 r2); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_1_split_goal_2 : note_value_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 r2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_1_split_goal_3 : note_value_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 r2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_1_split_goal_4 : note_value_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_1_split_goal_5 : note_value_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_1 : note_value_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_1_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_2_split_goal_1 : note_value_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1)); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_2_split_goal_2 : note_value_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_2_split_goal_3 : note_value_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_2_split_goal_4 : note_value_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_2_split_goal_5 : note_value_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_2 : note_value_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_3_split_goal_1 : note_value_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ r1 (r2-1)); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_3_split_goal_2 : note_value_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_3_split_goal_3 : note_value_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_3_split_goal_4 : note_value_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_3_split_goal_5 : note_value_entail_wit_2_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_3 : note_value_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_3_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_3_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_4_split_goal_1 : note_value_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1)); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_4_split_goal_2 : note_value_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_4_split_goal_3 : note_value_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_4_split_goal_4 : note_value_entail_wit_2_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_4_split_goal_5 : note_value_entail_wit_2_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_4 : note_value_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_4_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_4_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_4_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_5_split_goal_1 : note_value_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) r2); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_5_split_goal_2 : note_value_entail_wit_2_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) r2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_5_split_goal_3 : note_value_entail_wit_2_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) r2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_5_split_goal_4 : note_value_entail_wit_2_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_5_split_goal_5 : note_value_entail_wit_2_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_5 : note_value_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_5_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_5_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_5_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_5_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_5_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_6_split_goal_1 : note_value_entail_wit_2_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1)); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_6_split_goal_2 : note_value_entail_wit_2_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_6_split_goal_3 : note_value_entail_wit_2_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_6_split_goal_4 : note_value_entail_wit_2_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_6_split_goal_5 : note_value_entail_wit_2_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_6 : note_value_entail_wit_2_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_6_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_6_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_6_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_6_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_6_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_7_split_goal_1 : note_value_entail_wit_2_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ r1 (r2-1)); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_7_split_goal_2 : note_value_entail_wit_2_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_7_split_goal_3 : note_value_entail_wit_2_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_7_split_goal_4 : note_value_entail_wit_2_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_7_split_goal_5 : note_value_entail_wit_2_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_7 : note_value_entail_wit_2_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_7_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_7_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_7_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_7_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_7_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_8_split_goal_1 : note_value_entail_wit_2_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1)); try lia; try (left; reflexivity); try (right; reflexivity).
  all: rewrite ?E00, ?E10, ?E01, ?E11; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_8_split_goal_2 : note_value_entail_wit_2_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  replace (m+n-2) with t by lia.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_8_split_goal_3 : note_value_entail_wit_2_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  clear - PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH39.
  assert (E00 : ((t-1)*m+r1)*m+r2 = ((t-1)*m)*m+r1*m+r2) by ring.
  assert (E10 : ((t-1)*m+(r1-1))*m+r2 = ((t-1)*m)*m+(r1-1)*m+r2) by ring.
  assert (E01 : ((t-1)*m+r1)*m+(r2-1) = ((t-1)*m)*m+r1*m+r2-1) by ring.
  assert (E11 : ((t-1)*m+(r1-1))*m+(r2-1) = ((t-1)*m)*m+(r1-1)*m+r2-1) by ring.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  rewrite ?E00, ?E10, ?E01, ?E11 in HB.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_8_split_goal_4 : note_value_entail_wit_2_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_8_split_goal_5 : note_value_entail_wit_2_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  clear - PreH11 PreH13 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH24 PreH25 PreH26 PreH27 PreH28.
  Timeout 10 nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_8 : note_value_entail_wit_2_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_8_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_8_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_8_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_8_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_8_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_9_split_goal_1 : note_value_entail_wit_2_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ r1 r2);
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_9_split_goal_2 : note_value_entail_wit_2_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_9_split_goal_3 : note_value_entail_wit_2_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_9_split_goal_4 : note_value_entail_wit_2_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_9_split_goal_5 : note_value_entail_wit_2_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_9 : note_value_entail_wit_2_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_9_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_9_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_9_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_9_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_9_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_10_split_goal_1 : note_value_entail_wit_2_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1));
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_10_split_goal_2 : note_value_entail_wit_2_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_10_split_goal_3 : note_value_entail_wit_2_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_10_split_goal_4 : note_value_entail_wit_2_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_10_split_goal_5 : note_value_entail_wit_2_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_10 : note_value_entail_wit_2_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_10_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_10_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_10_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_10_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_10_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_11_split_goal_1 : note_value_entail_wit_2_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ r1 (r2-1));
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_11_split_goal_2 : note_value_entail_wit_2_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_11_split_goal_3 : note_value_entail_wit_2_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_11_split_goal_4 : note_value_entail_wit_2_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_11_split_goal_5 : note_value_entail_wit_2_11_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_11 : note_value_entail_wit_2_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_11_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_11_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_11_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_11_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_11_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_12_split_goal_1 : note_value_entail_wit_2_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1));
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_12_split_goal_2 : note_value_entail_wit_2_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_12_split_goal_3 : note_value_entail_wit_2_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_12_split_goal_4 : note_value_entail_wit_2_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_12_split_goal_5 : note_value_entail_wit_2_12_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_12 : note_value_entail_wit_2_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_12_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_12_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_12_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_12_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_12_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_13_split_goal_1 : note_value_entail_wit_2_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) r2);
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_13_split_goal_2 : note_value_entail_wit_2_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_13_split_goal_3 : note_value_entail_wit_2_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_13_split_goal_4 : note_value_entail_wit_2_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_13_split_goal_5 : note_value_entail_wit_2_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_13 : note_value_entail_wit_2_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_13_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_13_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_13_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_13_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_13_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_14_split_goal_1 : note_value_entail_wit_2_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1));
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_14_split_goal_2 : note_value_entail_wit_2_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_14_split_goal_3 : note_value_entail_wit_2_14_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_14_split_goal_4 : note_value_entail_wit_2_14_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_14_split_goal_5 : note_value_entail_wit_2_14_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_14 : note_value_entail_wit_2_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_14_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_14_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_14_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_14_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_14_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_15_split_goal_1 : note_value_entail_wit_2_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ r1 (r2-1));
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_15_split_goal_2 : note_value_entail_wit_2_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_15_split_goal_3 : note_value_entail_wit_2_15_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_15_split_goal_4 : note_value_entail_wit_2_15_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_15_split_goal_5 : note_value_entail_wit_2_15_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_15 : note_value_entail_wit_2_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_15_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_15_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_15_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_15_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_15_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_16_split_goal_1 : note_value_entail_wit_2_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply (notes_four_candidate_max__pred_a d m t r1 r2 _ (r1-1) (r2-1));
    try (left; reflexivity); try (right; reflexivity);
    repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_16_split_goal_2 : note_value_entail_wit_2_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_16_split_goal_3 : note_value_entail_wit_2_16_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH39) as HB.
  subst previous.
  repeat match goal with H : context [Znth ?idx ?xs ?z] |- _ => progress (ring_simplify idx in H) end;
  repeat match goal with |- context [Znth ?idx ?xs ?z] => progress (ring_simplify idx) end; lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_16_split_goal_4 : note_value_entail_wit_2_16_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r2 < m) by lia.
  assert (Hcolumn : 0 <= t-r2 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_16_split_goal_5 : note_value_entail_wit_2_16_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : 0 <= r1 < m) by lia.
  assert (Hcolumn : 0 <= t-r1 < n) by lia.
  assert (Hm : 0 < m) by lia.
  clear - Hrow Hcolumn Hm.
  nia.
Qed.

Lemma proof_of_note_value_entail_wit_2_16 : note_value_entail_wit_2_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_16_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_16_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_16_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_16_split_goal_4.
  - Goal_apply proof_of_note_value_entail_wit_2_16_split_goal_5.
Qed.

Lemma proof_of_note_value_entail_wit_2_17_split_goal_1 : note_value_entail_wit_2_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply notes_four_candidate_max__pred_boundary with (x := r1) (y := r2-1); try lia.
  all: intros; repeat rewrite Z.mul_add_distr_r.
  all: replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) by ring.
  all: replace ((t-1)*m*m+(r1-1)*m+(r2-1)) with ((t-1)*m*m+(r1-1)*m+r2-1) by ring.
  all: lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_17_split_goal_2 : note_value_entail_wit_2_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH34) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_17_split_goal_3 : note_value_entail_wit_2_17_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1) (r2-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH34) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_17_split_goal_4 : note_value_entail_wit_2_17_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hmul : (r2 + 1) * n <= m * n)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_r, Z.mul_1_l in Hmul.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_17 : note_value_entail_wit_2_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_17_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_17_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_17_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_17_split_goal_4.
Qed.

Lemma proof_of_note_value_entail_wit_2_18_split_goal_1 : note_value_entail_wit_2_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply notes_four_candidate_max__pred_boundary with (x := r1) (y := r2); try lia.
  all: intros; repeat rewrite Z.mul_add_distr_r.
  all: replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) by ring.
  all: replace ((t-1)*m*m+(r1-1)*m+(r2-1)) with ((t-1)*m*m+(r1-1)*m+r2-1) by ring.
  all: lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_18_split_goal_2 : note_value_entail_wit_2_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1) (r2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH34) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_18_split_goal_3 : note_value_entail_wit_2_18_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1) (r2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH34) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_18_split_goal_4 : note_value_entail_wit_2_18_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hmul : (r2 + 1) * n <= m * n)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_r, Z.mul_1_l in Hmul.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_18 : note_value_entail_wit_2_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_18_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_18_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_18_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_18_split_goal_4.
Qed.

Lemma proof_of_note_value_entail_wit_2_19_split_goal_1 : note_value_entail_wit_2_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply notes_four_candidate_max__pred_boundary with (x := r1) (y := r2); try lia.
  all: intros; repeat rewrite Z.mul_add_distr_r.
  all: replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) by ring.
  all: replace ((t-1)*m*m+(r1-1)*m+(r2-1)) with ((t-1)*m*m+(r1-1)*m+r2-1) by ring.
  all: lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_19_split_goal_2 : note_value_entail_wit_2_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1) (r2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH35) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_19_split_goal_3 : note_value_entail_wit_2_19_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1) (r2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH35) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_19_split_goal_4 : note_value_entail_wit_2_19_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hmul : (r1 + 1) * n <= m * n)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_r, Z.mul_1_l in Hmul.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_19 : note_value_entail_wit_2_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_19_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_19_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_19_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_19_split_goal_4.
Qed.

Lemma proof_of_note_value_entail_wit_2_20_split_goal_1 : note_value_entail_wit_2_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  eapply notes_four_candidate_max__pred_boundary with (x := r1-1) (y := r2); try lia.
  all: intros; repeat rewrite Z.mul_add_distr_r.
  all: replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) by ring.
  all: replace ((t-1)*m*m+(r1-1)*m+(r2-1)) with ((t-1)*m*m+(r1-1)*m+r2-1) by ring.
  all: lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_20_split_goal_2 : note_value_entail_wit_2_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH35) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_20_split_goal_3 : note_value_entail_wit_2_20_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst previous.
  pose proof (notes_predecessor_bounds__pred_a a d m n t (r1-1) (r2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH35) as Hb.
  repeat rewrite Z.mul_add_distr_r in Hb.
  replace ((t-1)*m*m+r1*m+(r2-1)) with ((t-1)*m*m+r1*m+r2-1) in Hb by ring.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_20_split_goal_4 : note_value_entail_wit_2_20_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hmul : (r1 + 1) * n <= m * n)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_r, Z.mul_1_l in Hmul.
  lia.
Qed.

Lemma proof_of_note_value_entail_wit_2_20 : note_value_entail_wit_2_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_entail_wit_2_20_split_goal_1.
  - Goal_apply proof_of_note_value_entail_wit_2_20_split_goal_2.
  - Goal_apply proof_of_note_value_entail_wit_2_20_split_goal_3.
  - Goal_apply proof_of_note_value_entail_wit_2_20_split_goal_4.
Qed.

Lemma proof_of_note_value_return_wit_1_split_goal_1 : note_value_return_wit_1_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(lia)) as W1.
  pose proof (PreH28 r2 c2 ltac:(lia)) as W2.
  subst c1 c2 t. lia.
Qed.

Lemma proof_of_note_value_return_wit_1_split_goal_2 : note_value_return_wit_1_split_goal_2.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(lia)) as W1.
  pose proof (PreH28 r2 c2 ltac:(lia)) as W2.
  subst c1 c2 t. lia.
Qed.

Lemma proof_of_note_value_return_wit_1_split_goal_3 : note_value_return_wit_1_split_goal_3.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  subst c1 c2 t.
  pose proof (notes_cell_four_predecessors__cell_recurrence a d m n
    (m+n-2) r1 r2 best
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia)
    ltac:(intros r c Hr Hc; pose proof (PreH28 r c ltac:(lia)); lia)
    PreH32 PreH26) as [Hnegative Hpositive].
  apply Hpositive. lia.
Qed.

Lemma proof_of_note_value_return_wit_1 : note_value_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_return_wit_1_split_goal_1.
  - Goal_apply proof_of_note_value_return_wit_1_split_goal_2.
  - Goal_apply proof_of_note_value_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_note_value_return_wit_2_split_goal_1 : note_value_return_wit_2_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(lia)) as W1.
  pose proof (PreH28 r2 c2 ltac:(lia)) as W2.
  subst c1 c2. lia.
Qed.

Lemma proof_of_note_value_return_wit_2_split_goal_2 : note_value_return_wit_2_split_goal_2.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  pose proof (PreH28 r1 c1 ltac:(lia)) as W1.
  pose proof (PreH28 r2 c2 ltac:(lia)) as W2.
  subst c1 c2. lia.
Qed.

Lemma proof_of_note_value_return_wit_2_split_goal_3 : note_value_return_wit_2_split_goal_3.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  subst c1 c2.
  pose proof (notes_cell_four_predecessors__cell_recurrence a d m n
    t r1 r2 best
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia)
    ltac:(intros r c Hr Hc; pose proof (PreH28 r c ltac:(lia)); lia)
    PreH32 PreH26) as [Hnegative Hpositive].
  apply Hpositive. lia.
Qed.

Lemma proof_of_note_value_return_wit_2 : note_value_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_return_wit_2_split_goal_1.
  - Goal_apply proof_of_note_value_return_wit_2_split_goal_2.
  - Goal_apply proof_of_note_value_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_note_value_return_wit_3_split_goal_1 : note_value_return_wit_3_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  subst c1 c2 t.
  pose proof (notes_cell_four_predecessors__cell_recurrence a d m n
    (m+n-2) r1 r2 best
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia)
    ltac:(intros r c Hr Hc; pose proof (PreH28 r c ltac:(lia)); lia)
    PreH32 PreH26) as [Hnegative Hpositive].
  apply Hnegative. lia.
Qed.

Lemma proof_of_note_value_return_wit_3 : note_value_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_note_value_return_wit_4_split_goal_1 : note_value_return_wit_4_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(lia).
  subst c1 c2.
  pose proof (notes_cell_four_predecessors__cell_recurrence a d m n
    t r1 r2 best
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia)
    ltac:(intros r c Hr Hc; pose proof (PreH28 r c ltac:(lia)); lia)
    PreH32 PreH26) as [Hnegative Hpositive].
  apply Hnegative. lia.
Qed.

Lemma proof_of_note_value_return_wit_4 : note_value_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_note_value_return_wit_5_split_goal_1 : note_value_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NotesCell. left. split; [reflexivity|].
  intros p q Hpair.
  destruct (notes_prefix_endpoint_member__invalid_prefix
    m n t r1 r1 p q Hpair)
    as [Hip [Hiq [Hbp Hbq]]].
  destruct Hpair as [Hp [Hq [Hlp [Hlq [Hfp [Hfq Hd]]]]]].
  specialize (Hd (r1,t-r1) Hip Hiq).
  destruct Hd as [Hs|He]; inversion Hs || inversion He; lia.
Qed.

Lemma proof_of_note_value_return_wit_5 : note_value_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_note_value_return_wit_6_split_goal_1 : note_value_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NotesCell. left. split; [reflexivity|].
  intros p q Hpair.
  destruct (notes_prefix_endpoint_member__invalid_prefix
    m n t r1 r2 p q Hpair)
    as [Hip [Hiq [Hbp Hbq]]].
  lia.
Qed.

Lemma proof_of_note_value_return_wit_6 : note_value_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_note_value_return_wit_7_split_goal_1 : note_value_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NotesCell. left. split; [reflexivity|].
  intros p q Hpair.
  destruct (notes_prefix_endpoint_member__invalid_prefix
    m n t r1 r2 p q Hpair)
    as [Hip [Hiq [Hbp Hbq]]].
  lia.
Qed.

Lemma proof_of_note_value_return_wit_7 : note_value_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_note_value_return_wit_8_split_goal_1 : note_value_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NotesCell. left. split; [reflexivity|].
  intros p q Hpair.
  destruct (notes_prefix_endpoint_member__invalid_prefix
    m n t r1 r2 p q Hpair)
    as [Hip [Hiq [Hbp Hbq]]].
  lia.
Qed.

Lemma proof_of_note_value_return_wit_8 : note_value_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_note_value_return_wit_9_split_goal_1 : note_value_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NotesCell. left. split; [reflexivity|].
  intros p q Hpair.
  destruct (notes_prefix_endpoint_member__invalid_prefix
    m n t r1 r2 p q Hpair)
    as [Hip [Hiq [Hbp Hbq]]].
  lia.
Qed.

Lemma proof_of_note_value_return_wit_9 : note_value_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_value_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_note_value_partial_solve_wit_4_pure_split_goal_1 : note_value_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_4_pure_split_goal_2 : note_value_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_4_pure_split_goal_3 : note_value_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_4_pure_split_goal_4 : note_value_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_4_pure : note_value_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_4_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_6_pure_split_goal_1 : note_value_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH48.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH48)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_6_pure_split_goal_2 : note_value_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH48.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH48)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_6_pure_split_goal_3 : note_value_partial_solve_wit_6_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH48.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH48)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_6_pure_split_goal_4 : note_value_partial_solve_wit_6_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH48.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH48)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_6_pure : note_value_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_6_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_6_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_6_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_8_pure_split_goal_1 : note_value_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_8_pure_split_goal_2 : note_value_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_8_pure_split_goal_3 : note_value_partial_solve_wit_8_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_8_pure_split_goal_4 : note_value_partial_solve_wit_8_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_8_pure : note_value_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_8_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_8_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_8_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_10_pure_split_goal_1 : note_value_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_10_pure_split_goal_2 : note_value_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_10_pure_split_goal_3 : note_value_partial_solve_wit_10_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_10_pure_split_goal_4 : note_value_partial_solve_wit_10_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_10_pure : note_value_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_10_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_10_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_10_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_12_pure_split_goal_1 : note_value_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH21, PreH35.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_12_pure_split_goal_2 : note_value_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH21, PreH35.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_12_pure_split_goal_3 : note_value_partial_solve_wit_12_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_12_pure_split_goal_4 : note_value_partial_solve_wit_12_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_12_pure : note_value_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_12_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_12_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_12_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_14_pure_split_goal_1 : note_value_partial_solve_wit_14_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH21, PreH35.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_14_pure_split_goal_2 : note_value_partial_solve_wit_14_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH21, PreH35.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_14_pure_split_goal_3 : note_value_partial_solve_wit_14_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_14_pure_split_goal_4 : note_value_partial_solve_wit_14_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH51.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH51)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_14_pure : note_value_partial_solve_wit_14_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_14_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_14_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_14_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_14_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_16_pure_split_goal_1 : note_value_partial_solve_wit_16_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH49.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH49)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_16_pure_split_goal_2 : note_value_partial_solve_wit_16_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH49.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH49)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_16_pure_split_goal_3 : note_value_partial_solve_wit_16_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH49.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH49)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_16_pure_split_goal_4 : note_value_partial_solve_wit_16_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH49.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH49)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_16_pure : note_value_partial_solve_wit_16_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_16_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_16_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_16_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_16_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_18_pure_split_goal_1 : note_value_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_18_pure_split_goal_2 : note_value_partial_solve_wit_18_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_18_pure_split_goal_3 : note_value_partial_solve_wit_18_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_18_pure_split_goal_4 : note_value_partial_solve_wit_18_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_18_pure : note_value_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_18_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_18_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_18_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_18_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_20_pure_split_goal_1 : note_value_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_20_pure_split_goal_2 : note_value_partial_solve_wit_20_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_20_pure_split_goal_3 : note_value_partial_solve_wit_20_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_20_pure_split_goal_4 : note_value_partial_solve_wit_20_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_20_pure : note_value_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_20_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_20_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_20_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_20_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_22_pure_split_goal_1 : note_value_partial_solve_wit_22_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_22_pure_split_goal_2 : note_value_partial_solve_wit_22_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) r2 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+r2) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_22_pure_split_goal_3 : note_value_partial_solve_wit_22_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_22_pure_split_goal_4 : note_value_partial_solve_wit_22_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval_2.
  try subst retval.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_22_pure : note_value_partial_solve_wit_22_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_22_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_22_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_22_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_22_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_24_pure_split_goal_1 : note_value_partial_solve_wit_24_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_24_pure_split_goal_2 : note_value_partial_solve_wit_24_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) r1 (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+r1)*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_24_pure_split_goal_3 : note_value_partial_solve_wit_24_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_24_pure_split_goal_4 : note_value_partial_solve_wit_24_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try subst retval.
  try subst retval_2.
  subst t previous.
  pose proof (notes_table_entry_bounds__bounds_final a d m n (m+n-2) (r1-1) (r2-1) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  match goal with
  | |- _ <= Znth ?idx d 0 => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  | |- Znth ?idx d 0 <= _ => replace idx with (((m+n-2-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  first [exact (proj1 Hb) | exact (proj2 Hb)].
Qed.

Lemma proof_of_note_value_partial_solve_wit_24_pure : note_value_partial_solve_wit_24_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_24_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_24_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_24_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_24_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_26_pure_split_goal_1 : note_value_partial_solve_wit_26_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH25, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_26_pure_split_goal_2 : note_value_partial_solve_wit_26_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH25, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_26_pure_split_goal_3 : note_value_partial_solve_wit_26_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_26_pure_split_goal_4 : note_value_partial_solve_wit_26_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_26_pure : note_value_partial_solve_wit_26_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_26_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_26_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_26_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_26_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_28_pure_split_goal_1 : note_value_partial_solve_wit_28_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH22, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_28_pure_split_goal_2 : note_value_partial_solve_wit_28_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH22, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_28_pure_split_goal_3 : note_value_partial_solve_wit_28_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_28_pure_split_goal_4 : note_value_partial_solve_wit_28_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_28_pure : note_value_partial_solve_wit_28_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_28_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_28_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_28_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_28_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_30_pure_split_goal_1 : note_value_partial_solve_wit_30_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH25, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+r2) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_30_pure_split_goal_2 : note_value_partial_solve_wit_30_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH25, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+r2) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) r2
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_30_pure_split_goal_3 : note_value_partial_solve_wit_30_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_30_pure_split_goal_4 : note_value_partial_solve_wit_30_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_30_pure : note_value_partial_solve_wit_30_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_30_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_30_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_30_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_30_pure_split_goal_4.
Qed.

Lemma proof_of_note_value_partial_solve_wit_32_pure_split_goal_1 : note_value_partial_solve_wit_32_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH22, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_32_pure_split_goal_2 : note_value_partial_solve_wit_32_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  rewrite PreH22, PreH39.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+r1)*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t r1 (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_32_pure_split_goal_3 : note_value_partial_solve_wit_32_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj1 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_32_pure_split_goal_4 : note_value_partial_solve_wit_32_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  clear - PreH6 PreH19 PreH20 PreH23 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH55.
  match goal with
  | |- context [Znth ?idx d 0] =>
      replace idx with (((t-1)*m+(r1-1))*m+(r2-1)) by ring
  end.
  exact (proj2 (notes_table_entry_bounds__bounds_normal a d m n t (r1-1) (r2-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH55)).
Qed.

Lemma proof_of_note_value_partial_solve_wit_32_pure : note_value_partial_solve_wit_32_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_value_partial_solve_wit_32_pure_split_goal_1.
  - Goal_apply proof_of_note_value_partial_solve_wit_32_pure_split_goal_2.
  - Goal_apply proof_of_note_value_partial_solve_wit_32_pure_split_goal_3.
  - Goal_apply proof_of_note_value_partial_solve_wit_32_pure_split_goal_4.
Qed.

Lemma proof_of_note_solve_entail_wit_1_split_goal_1 : note_solve_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_note_solve_entail_wit_1 : note_solve_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_solve_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_note_solve_entail_wit_3 : note_solve_entail_wit_3.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  assert (Hi : i = (m+n-1)*m*m) by (clear - PreH1 PreH7; lia).
  subst i.
  prop_apply_p (IntArray.full_Zlength dp ((m+n-1)*m*m) (replace_Znth 0 0 d)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  assert (Hcap : 0 < (m+n-1)*m*m) by (clear - PreH2 PreH4; nia).
  assert (Hlast : ((m+n-2)*m+m-1)*m+m-1 = (m+n-1)*m*m-1) by ring.
  Exists (replace_Znth 0 0 d).
  split_pure_spatial.
  - cancel (IntArray.full dp ((m+n-1)*m*m) (replace_Znth 0 0 d)).
    cancel (IntArray.full grid (m*n) a).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (rewrite Zlength_replace_Znth; exact Hlen).
    apply (notes_progress_initial_sized__initial_runtime a d m n
      (conj PreH2 PreH3) (conj PreH4 PreH5) Hlen PreH12 PreH10).
Qed.

Lemma proof_of_note_solve_entail_wit_5_split_goal_1 : note_solve_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  apply notes_flat_index_bound_sized__table_runtime; lia.
Qed.

Lemma proof_of_note_solve_entail_wit_5 : note_solve_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_solve_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_note_solve_entail_wit_6_split_goal_1 : note_solve_entail_wit_6_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  apply notes_progress_store_sized__table_runtime; try assumption; lia.
Qed.

Lemma proof_of_note_solve_entail_wit_6_split_goal_2 : note_solve_entail_wit_6_split_goal_2.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_note_solve_entail_wit_6_split_goal_3 : note_solve_entail_wit_6_split_goal_3.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  apply notes_flat_index_bound_sized__table_runtime; lia.
Qed.

Lemma proof_of_note_solve_entail_wit_6 : note_solve_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_solve_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_note_solve_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_note_solve_entail_wit_6_split_goal_3.
Qed.

Lemma proof_of_note_solve_entail_wit_7_split_goal_1 : note_solve_entail_wit_7_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  unfold NotesTableProgress in *.
  intros s x y Hs Hx Hy Hdone.
  apply PreH19; try assumption; lia.
Qed.

Lemma proof_of_note_solve_entail_wit_7 : note_solve_entail_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_solve_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_note_solve_entail_wit_8_split_goal_1 : note_solve_entail_wit_8_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  unfold NotesTableProgress in *.
  intros s x y Hs Hx Hy Hdone.
  apply PreH16; try assumption; lia.
Qed.

Lemma proof_of_note_solve_entail_wit_8_split_goal_2 : note_solve_entail_wit_8_split_goal_2.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  clear - PreH2. nia.
Qed.

Lemma proof_of_note_solve_entail_wit_8 : note_solve_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_solve_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_note_solve_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_note_solve_return_wit_1_split_goal_1 : note_solve_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (notes_completed_cell__final_result a d m n t PreH2 PreH4 ltac:(clear - PreH1; lia) PreH16) as [_ Hb].
  cbn zeta in Hb.
  clear - Hb PreH3 PreH5.
  lia.
Qed.

Lemma proof_of_note_solve_return_wit_1_split_goal_2 : note_solve_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (notes_completed_cell__final_result a d m n t PreH2 PreH4 ltac:(clear - PreH1; lia) PreH16) as [Hcell Hb].
  assert (Hw : forall r c, 0 <= r < m -> 0 <= c < n -> 0 <= Znth (r*n+c) a 0).
  { intros r c [Hr Hr'] [Hc Hc'].
    exact (proj1 (PreH12 r c (conj (conj (conj Hr Hr') Hc) Hc'))). }
  exact (proj2 (notes_final_cell_answer__final_result a m n _ PreH2 PreH4 Hw Hcell)).
Qed.

Lemma proof_of_note_solve_return_wit_1_split_goal_3 : note_solve_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  pose proof (notes_completed_cell__final_result a d m n t PreH2 PreH4 ltac:(clear - PreH1; lia) PreH16) as [Hcell Hb].
  assert (Hw : forall r c, 0 <= r < m -> 0 <= c < n -> 0 <= Znth (r*n+c) a 0).
  { intros r c [Hr Hr'] [Hc Hc'].
    exact (proj1 (PreH12 r c (conj (conj (conj Hr Hr') Hc) Hc'))). }
  exact (proj1 (notes_final_cell_answer__final_result a m n _ PreH2 PreH4 Hw Hcell)).
Qed.

Lemma proof_of_note_solve_return_wit_1 : note_solve_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_note_solve_return_wit_1_split_goal_1.
  - Goal_apply proof_of_note_solve_return_wit_1_split_goal_2.
  - Goal_apply proof_of_note_solve_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_note_solve_partial_solve_wit_3_pure_split_goal_1 : note_solve_partial_solve_wit_3_pure_split_goal_1.
Proof.
  Timeout 30 LLM_pre_process ltac:(idtac).
  all: (dump_pre_spatial;
    unfold NotesTableProgress in *;
    intros s x y Hs Hx Hy Hdone;
    apply PreH31; try assumption; lia).
Qed.

Lemma proof_of_note_solve_partial_solve_wit_3_pure : note_solve_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_note_solve_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_note_solve_entail_wit_2 : note_solve_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength dp 0 (i+1) (d ++ cons (-1) nil)).
  Intros_p Hlen.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
  Exists (d ++ cons (-1) nil).
  split_pure_spatial; [cancel; cancel (IntArray.seg dp 0 (i+1) (d ++ cons (-1) nil))|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  intros k Hk. destruct (Z_lt_dec k i).
  - rewrite app_Znth1 by lia. apply PreH12. lia.
  - assert (k = i) by lia. subst k. rewrite app_Znth2 by lia.
    replace (i - Zlength d) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.
