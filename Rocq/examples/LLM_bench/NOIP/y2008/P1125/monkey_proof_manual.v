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
From SimpleC.EE.LLM_bench.NOIP.y2008.P1125 Require Import monkey_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1125 Require Import monkey_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1125.monkey_lib.
Local Open Scope sac.

Lemma proof_of_is_prime_small_entail_wit_1_split_goal_1 : is_prime_small_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_is_prime_small_entail_wit_1 : is_prime_small_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_prime_small_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_is_prime_small_return_wit_1_split_goal_1 : is_prime_small_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold MonkeyPrime.
  split; [lia |].
  intros q Hq [k Hk].
  apply (PreH6 q k); lia.
Qed.

Lemma proof_of_is_prime_small_return_wit_1 : is_prime_small_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_prime_small_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_is_prime_small_return_wit_2_split_goal_1 : is_prime_small_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  intros [_ Hp].
  apply (Hp d ltac:(lia)).
  apply (proj1 (Z.rem_divide x d ltac:(lia))).
  exact PreH1.
Qed.

Lemma proof_of_is_prime_small_return_wit_2 : is_prime_small_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_prime_small_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_is_prime_small_return_wit_3_split_goal_1 : is_prime_small_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  intros [Hlow _]. lia.
Qed.

Lemma proof_of_is_prime_small_return_wit_3 : is_prime_small_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_prime_small_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_lucky_word_safety_wit_7_split_goal_1 : lucky_word_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  specialize (PreH6 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_lucky_word_safety_wit_7_split_goal_2 : lucky_word_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  specialize (PreH6 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_lucky_word_safety_wit_7 : lucky_word_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_lucky_word_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_1_split_goal_1 : lucky_word_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_lucky_word_entail_wit_1_split_goal_2 : lucky_word_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_lucky_word_entail_wit_1 : lucky_word_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_2_split_goal_1 : lucky_word_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z_lt_dec j i).
  - rewrite app_Znth1 by lia. apply PreH9. lia.
  - assert (j = i) by lia. subst j. rewrite app_Znth2 by lia.
    replace (i - Zlength written) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_lucky_word_entail_wit_2_split_goal_2 : lucky_word_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_2 : lucky_word_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_3 : lucky_word_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hi : i = 26) by lia.
  rewrite Hi in *.
  rewrite (IntArray.undef_seg_empty freq 26).
  Exists written.
  unfold IntArray.full, IntArray.seg, indexed_full.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros j Hj.
    specialize (PreH9 j Hj).
    rewrite PreH9.
    unfold LetterCount.
    unfold sublist; simpl.
    rewrite Zlength_nil.
    lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_4_split_goal_1 : lucky_word_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH6 i ltac:(lia)) as Hchar.
  pose proof (PreH9 (Znth i word 0 - 97) ltac:(lia)) as Hcount.
  lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_4_split_goal_2 : lucky_word_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH6 i ltac:(lia)) as Hchar.
  pose proof (PreH9 (Znth i word 0 - 97) ltac:(lia)) as Hcount.
  lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_4_split_goal_3 : lucky_word_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH6 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_4_split_goal_4 : lucky_word_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH6 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_4 : lucky_word_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_lucky_word_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_lucky_word_entail_wit_4_split_goal_4.
Qed.

Lemma proof_of_lucky_word_entail_wit_5_split_goal_1 : lucky_word_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 j H) as [[Hcount Hnonneg] Hupper].
  rewrite (letter_count_prefix_step__counting_transition word i (j+97)) by lia.
  destruct (Z.eq_dec j c) as [Heq | Hneq].
  - subst j.
    rewrite Znth_replace_Znth_Same by lia.
    assert (He : Z.eqb (c+97) (Znth i word 0) = true) by (apply Z.eqb_eq; lia).
    rewrite He. repeat split; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    assert (He : Z.eqb (j+97) (Znth i word 0) = false) by (apply Z.eqb_neq; lia).
    rewrite He. repeat split; lia.
Qed.

Lemma proof_of_lucky_word_entail_wit_5_split_goal_2 : lucky_word_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth. exact PreH4.
Qed.

Lemma proof_of_lucky_word_entail_wit_5 : lucky_word_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_6_split_goal_1 : lucky_word_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply frequency_extrema_empty__extrema_transition.
Qed.

Lemma proof_of_lucky_word_entail_wit_6_split_goal_2 : lucky_word_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Ei : i = n) by lia.
  subst i. rewrite <- PreH4 in PreH9.
  rewrite sublist_self in PreH9 by reflexivity.
  rewrite PreH4 in PreH9.
  exact (PreH9 j H).
Qed.

Lemma proof_of_lucky_word_entail_wit_6 : lucky_word_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_1_split_goal_1 : lucky_word_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH10 i ltac:(lia)) as Hc.
  pose proof (frequency_extrema_step__extrema_transition counts i maximum minimum
    (Znth i counts 0) ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia) PreH17) as Hstep.
  assert (Epos : Z.ltb 0 (Znth i counts 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Epos in Hstep.
  rewrite Z.max_r in Hstep by lia.
  rewrite Z.min_r in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_1_split_goal_2 : lucky_word_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH10 i ltac:(lia)) as Hc. tauto.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_1 : lucky_word_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_7_1_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_2_split_goal_1 : lucky_word_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH10 i ltac:(lia)) as Hc.
  pose proof (frequency_extrema_step__extrema_transition counts i maximum minimum
    (Znth i counts 0) ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia) PreH17) as Hstep.
  assert (Epos : Z.ltb 0 (Znth i counts 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Epos in Hstep.
  rewrite Z.max_l in Hstep by lia.
  rewrite Z.min_r in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_2 : lucky_word_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lucky_word_entail_wit_7_2_split_goal_1.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_3_split_goal_1 : lucky_word_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH10 i ltac:(lia)) as Hc.
  pose proof (frequency_extrema_step__extrema_transition counts i maximum minimum
    (Znth i counts 0) ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia) PreH17) as Hstep.
  assert (Epos : Z.ltb 0 (Znth i counts 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Epos in Hstep.
  rewrite Z.max_r in Hstep by lia.
  rewrite Z.min_l in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_3_split_goal_2 : lucky_word_entail_wit_7_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH10 i ltac:(lia)) as Hc. tauto.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_3 : lucky_word_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lucky_word_entail_wit_7_3_split_goal_1.
  - Goal_apply proof_of_lucky_word_entail_wit_7_3_split_goal_2.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_4_split_goal_1 : lucky_word_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH10 i ltac:(lia)) as Hc.
  pose proof (frequency_extrema_step__extrema_transition counts i maximum minimum
    (Znth i counts 0) ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia) PreH17) as Hstep.
  assert (Epos : Z.ltb 0 (Znth i counts 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Epos in Hstep.
  rewrite Z.max_l in Hstep by lia.
  rewrite Z.min_l in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_4 : lucky_word_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lucky_word_entail_wit_7_4_split_goal_1.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_5_split_goal_1 : lucky_word_entail_wit_7_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH8 i ltac:(lia)) as Hc.
  pose proof (frequency_extrema_step__extrema_transition counts i maximum minimum
    (Znth i counts 0) ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia) PreH15) as Hstep.
  assert (Epos : Z.ltb 0 (Znth i counts 0) = false) by (apply Z.ltb_ge; lia).
  rewrite Epos in Hstep. exact Hstep.
Qed.

Lemma proof_of_lucky_word_entail_wit_7_5 : lucky_word_entail_wit_7_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lucky_word_entail_wit_7_5_split_goal_1.
Qed.

Lemma proof_of_lucky_word_return_wit_1_split_goal_1 : lucky_word_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = 26) by lia. subst i.
  pose proof (frequency_extrema_result__frequency_result word counts maximum minimum
    ltac:(lia) (word_member_ascii__frequency_result word n PreH6 PreH8)
    PreH7 (fun j Hj => proj1 (proj1 (PreH9 j Hj))) PreH16) as [Hmax [Hmin Horder]].
  unfold LuckyWordSpec. exists maximum, minimum.
  exact (conj Hmax (conj Hmin (or_intror (conj PreH2 eq_refl)))).
Qed.

Lemma proof_of_lucky_word_return_wit_1 : lucky_word_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lucky_word_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_lucky_word_return_wit_2_split_goal_1 : lucky_word_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = 26) by lia. subst i.
  pose proof (frequency_extrema_result__frequency_result word counts maximum minimum
    ltac:(lia) (word_member_ascii__frequency_result word n PreH6 PreH8)
    PreH7 (fun j Hj => proj1 (proj1 (PreH9 j Hj))) PreH16) as [Hmax [Hmin Horder]].
  unfold LuckyWordSpec. exists maximum, minimum.
  exact (conj Hmax (conj Hmin (or_introl (conj PreH2 eq_refl)))).
Qed.

Lemma proof_of_lucky_word_return_wit_2 : lucky_word_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lucky_word_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_lucky_word_partial_solve_wit_6_pure_split_goal_1 : lucky_word_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = 26) by lia. subst i.
  pose proof (frequency_extrema_result__frequency_result word counts maximum minimum
    ltac:(lia) (word_member_ascii__frequency_result word n PreH14 PreH16)
    PreH15 (fun j Hj => proj1 (proj1 (PreH17 j Hj))) PreH24) as [Hmax [Hmin Horder]].
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_lucky_word_partial_solve_wit_6_pure : lucky_word_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lucky_word_partial_solve_wit_6_pure_split_goal_1.
Qed.

Lemma proof_of_is_prime_small_entail_wit_2_split_goal_1 : is_prime_small_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec q d).
  - apply PreH7. lia.
  - assert (q = d) by lia. subst q. intro Heq.
    apply PreH1. rewrite Heq.
    apply Z.rem_mul. lia.
Qed.

Lemma proof_of_is_prime_small_entail_wit_2 : is_prime_small_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_is_prime_small_entail_wit_2_split_goal_1.
Qed.
