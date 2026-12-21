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
From SimpleC.EE.LLM_bench.NOIP.y2016.P2058 Require Import harbor_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2058 Require Import harbor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2058.harbor_lib.
Local Open Scope sac.

Lemma proof_of_harbor_safety_wit_17_split_goal_1 : harbor_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH25 nation ltac:(lia)) as Hfrequency.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_harbor_safety_wit_17_split_goal_2 : harbor_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH25 nation ltac:(lia)) as Hfrequency.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_harbor_safety_wit_17 : harbor_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_harbor_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_harbor_safety_wit_23_split_goal_1 : harbor_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH9 boat ltac:(lia)) as Htime.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_harbor_safety_wit_23_split_goal_2 : harbor_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH9 boat ltac:(lia)) as Htime.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_harbor_safety_wit_23 : harbor_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_harbor_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_harbor_safety_wit_25_split_goal_1 : harbor_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 nation ltac:(lia)) as Hfrequency.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_harbor_safety_wit_25_split_goal_2 : harbor_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 nation ltac:(lia)) as Hfrequency.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_harbor_safety_wit_25 : harbor_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_harbor_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_harbor_entail_wit_1_split_goal_1 : harbor_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_harbor_entail_wit_1 : harbor_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_harbor_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_harbor_entail_wit_3 : harbor_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hc : c = 100001) by lia.
  subst c.
  assert (Hend : Znth 0 se 0 = 0) by (unfold Pre in PreH6; tauto).
  assert (Hz : forall j, 0 <= j <= 100000 -> Znth j fl 0 = 0)
    by (intros j Hj; apply PreH9; lia).
  pose proof (empty_window__initialization co fl Hz) as [Hcount Hfreq].
  assert (Hwindow : CountryWindow co fl 0 0 0)
    by (unfold CountryWindow; split; [exact Hfreq | symmetry; exact Hcount]).
  assert (Hco : forall p, 0 <= p < total -> 1 <= Znth p co 0 <= 100000).
  { assert (HF : Forall (fun c => 1 <= c <= 100000) co)
      by (unfold Pre in PreH6; tauto).
    assert (HL : Zlength co = total) by (unfold Pre in PreH6; tauto).
    intros p Hp. apply (proj1 (Forall_Znth _ 0 co) HF). lia. }
  assert (Hst : forall b, 0 <= b < n -> 1 <= Znth b st 0 <= 1000000000).
  { assert (HF : Forall (fun t => 1 <= t <= 1000000000) st)
      by (unfold Pre in PreH6; tauto).
    assert (HL : Zlength st = n) by (unfold Pre in PreH6; tauto).
    intros b Hb. apply (proj1 (Forall_Znth _ 0 st) HF). lia. }
  Exists fl (@nil Z) 100001 0 0 0 0.
  rewrite (IntArray.undef_seg_empty frequency 100001).
  change (IntArray.seg frequency 0 100001 fl)
    with (IntArray.full frequency 100001 fl).
  rewrite (IntArray.seg_empty answer 0 0).
  split_pure_spatial.
  - cancel (IntArray.full frequency 100001 fl).
    cancel.
    apply IntArray.undef_full_to_undef_seg.
  - split_pures; dump_pre_spatial;
      try assumption; try lia.
    + intros j Hj. rewrite Hz by exact Hj. lia.
    + unfold HarborAnswers. intros b Hb. lia.
Qed.

Lemma proof_of_harbor_entail_wit_4_split_goal_1 : harbor_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: eapply (expired_prefix_mono__control n total st se pt co boat head); eauto; lia.
Qed.

Lemma proof_of_harbor_entail_wit_4_split_goal_2 : harbor_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (ends_bound__control n total st se pt co (boat + 1) PreH13 ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_4_split_goal_3 : harbor_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite PreH21; eapply (ends_adjacent__control n total st se pt co boat); eauto; lia.
Qed.

Lemma proof_of_harbor_entail_wit_4 : harbor_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_harbor_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_harbor_entail_wit_5_split_goal_1 : harbor_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH14 tail ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_5_split_goal_2 : harbor_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH14 tail ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_5 : harbor_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_harbor_entail_wit_6_1_split_goal_1 : harbor_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH6.
  eapply frequency_bounds_increment__append; eauto; lia.
Qed.

Lemma proof_of_harbor_entail_wit_6_1_split_goal_2 : harbor_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH6.
  replace (0 + 1) with (Znth nation fl 0 + 1) by lia.
  destruct PreH30 as [Hfrequency Hdistinct].
  unfold CountryWindow. split.
  - eapply window_append__append; eauto; lia.
  - pose proof (country_count_frequency_append__append co fl head
      tail nation ltac:(lia) ltac:(lia) ltac:(lia) PreH11
      Hfrequency) as Hcount.
    destruct (Z.eq_dec (Znth nation fl 0) 0); lia.
Qed.

Lemma proof_of_harbor_entail_wit_6_1 : harbor_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_6_1_split_goal_2.
Qed.

Lemma proof_of_harbor_entail_wit_6_2_split_goal_1 : harbor_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH6.
  eapply frequency_bounds_increment__append; eauto; lia.
Qed.

Lemma proof_of_harbor_entail_wit_6_2_split_goal_2 : harbor_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH6.
  destruct PreH30 as [Hfrequency Hdistinct].
  unfold CountryWindow. split.
  - eapply window_append__append; eauto; lia.
  - pose proof (country_count_frequency_append__append co fl head
      tail nation ltac:(lia) ltac:(lia) ltac:(lia) PreH11
      Hfrequency) as Hcount.
    destruct (Z.eq_dec (Znth nation fl 0) 0); lia.
Qed.

Lemma proof_of_harbor_entail_wit_6_2 : harbor_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_6_2_split_goal_2.
Qed.

Lemma proof_of_harbor_entail_wit_7_split_goal_1 : harbor_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: assert (Htl : tail = limit) by lia.
  all: rewrite <- PreH23, <- Htl; eauto.
Qed.

Lemma proof_of_harbor_entail_wit_7_split_goal_2 : harbor_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: assert (Htl : tail = limit) by lia.
  all: rewrite <- Htl; exact PreH26.
Qed.

Lemma proof_of_harbor_entail_wit_7_split_goal_3 : harbor_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH15 boat ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_7_split_goal_4 : harbor_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH15 boat ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_7 : harbor_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_harbor_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_harbor_entail_wit_7_split_goal_4.
Qed.

Lemma proof_of_harbor_entail_wit_8_split_goal_1 : harbor_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH15 head ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_8_split_goal_2 : harbor_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH15 head ltac:(lia)); lia.
Qed.

Lemma proof_of_harbor_entail_wit_8 : harbor_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_harbor_entail_wit_9_1_split_goal_1 : harbor_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hfreq Hcount].
  assert (Hlen : Zlength fl = 100001).
  { rewrite Zlength_replace_Znth in PreH6. exact PreH6. }
  pose proof (window_remove__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq) as Hnew.
  rewrite <- PreH26. apply (window_bounds__remove co _ (head+1) tail ltac:(lia) Hnew); assumption.
Qed.

Lemma proof_of_harbor_entail_wit_9_1_split_goal_2 : harbor_entail_wit_9_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hfreq Hcount].
  assert (Hlen : Zlength fl = 100001).
  { rewrite Zlength_replace_Znth in PreH6. exact PreH6. }
  pose proof (window_remove__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq) as Hnew.
  pose proof (removed_count_zero__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq PreH7) as Hdistinct.
  unfold CountryWindow. split; [exact Hnew|]. lia.
Qed.

Lemma proof_of_harbor_entail_wit_9_1_split_goal_3 : harbor_entail_wit_9_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hfreq Hcount].
  assert (Hlen : Zlength fl = 100001).
  { rewrite Zlength_replace_Znth in PreH6. exact PreH6. }
  pose proof (window_remove__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq) as Hnew.
  pose proof (removed_count_zero__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq PreH7) as Hdistinct.
  pose proof (country_count_bounds__remove co (head+1) tail ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_harbor_entail_wit_9_1 : harbor_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_9_1_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_9_1_split_goal_2.
  - Goal_apply proof_of_harbor_entail_wit_9_1_split_goal_3.
Qed.

Lemma proof_of_harbor_entail_wit_9_2_split_goal_1 : harbor_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hfreq Hcount].
  assert (Hlen : Zlength fl = 100001).
  { rewrite Zlength_replace_Znth in PreH6. exact PreH6. }
  pose proof (window_remove__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq) as Hnew.
  rewrite <- PreH26. apply (window_bounds__remove co _ (head+1) tail ltac:(lia) Hnew); assumption.
Qed.

Lemma proof_of_harbor_entail_wit_9_2_split_goal_2 : harbor_entail_wit_9_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hfreq Hcount].
  assert (Hlen : Zlength fl = 100001).
  { rewrite Zlength_replace_Znth in PreH6. exact PreH6. }
  pose proof (window_remove__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq) as Hnew.
  pose proof (removed_count_nonzero__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq PreH7) as Hdistinct.
  unfold CountryWindow. split; [exact Hnew|]. lia.
Qed.

Lemma proof_of_harbor_entail_wit_9_2_split_goal_3 : harbor_entail_wit_9_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH33 as [Hfreq Hcount].
  assert (Hlen : Zlength fl = 100001).
  { rewrite Zlength_replace_Znth in PreH6. exact PreH6. }
  pose proof (window_remove__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq) as Hnew.
  pose proof (removed_count_nonzero__remove co fl head tail nation ltac:(lia) ltac:(lia) Hlen ltac:(lia) PreH12 Hfreq PreH7) as Hdistinct.
  pose proof (country_count_bounds__remove co (head+1) tail ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_harbor_entail_wit_9_2 : harbor_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_9_2_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_9_2_split_goal_2.
  - Goal_apply proof_of_harbor_entail_wit_9_2_split_goal_3.
Qed.

Lemma proof_of_harbor_entail_wit_10_1_split_goal_1 : harbor_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct PreH28 as [_ Hcount].
  apply answers_append__window_result.
  - lia.
  - lia.
  - exact PreH31.
  - rewrite Hcount.
    eapply recent_window_equiv__window_result.
    + exact PreH13.
    + lia.
    + lia.
    + lia.
    + exact PreH21.
    + intros p Hp. rewrite <- PreH23. apply PreH30. exact Hp.
    + left. lia.
Qed.

Lemma proof_of_harbor_entail_wit_10_1_split_goal_2 : harbor_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (boat + 1 - 1) with boat by lia.
  all: rewrite <- PreH23; eauto.
Qed.

Lemma proof_of_harbor_entail_wit_10_1 : harbor_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_10_1_split_goal_2.
Qed.

Lemma proof_of_harbor_entail_wit_10_2_split_goal_1 : harbor_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1.
  destruct PreH29 as [_ Hcount].
  apply answers_append__window_result.
  - lia.
  - lia.
  - exact PreH32.
  - rewrite Hcount.
    eapply recent_window_equiv__window_result.
    + exact PreH14.
    + lia.
    + lia.
    + lia.
    + exact PreH22.
    + intros p Hp. rewrite <- PreH24. apply PreH31. exact Hp.
    + right. lia.
Qed.

Lemma proof_of_harbor_entail_wit_10_2_split_goal_2 : harbor_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (boat + 1 - 1) with boat by lia.
  all: rewrite <- PreH24; eauto.
Qed.

Lemma proof_of_harbor_entail_wit_10_2 : harbor_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_harbor_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_harbor_entail_wit_10_2_split_goal_2.
Qed.

Lemma proof_of_harbor_return_wit_1 : harbor_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hb : boat = n) by lia. subst boat.
  prop_apply_p (IntArray.seg_Zlength answer 0 n al).
  Intros_p Hlen.
  Exists fl al.
  change (IntArray.seg answer 0 n al)
    with (IntArray.full answer n al).
  rewrite (IntArray.undef_seg_empty answer n).
  split_pure_spatial.
  - cancel (IntArray.full answer n al).
    cancel.
  - dump_pre_spatial.
    assert (Hst : Zlength st = n) by (unfold Pre in PreH7; tauto).
    unfold Spec. rewrite Hst. split; [lia | exact PreH22].
Qed.

Lemma proof_of_harbor_entail_wit_2_split_goal_1 : harbor_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength fl = c).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1. lia. }
  destruct (Z.eq_dec j c) as [Heq | Hneq].
  - subst j. rewrite app_Znth2 by lia. rewrite Hlen.
    replace (c - c) with 0 by lia. reflexivity.
  - rewrite app_Znth1 by lia. apply PreH14. lia.
Qed.

Lemma proof_of_harbor_entail_wit_2 : harbor_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_harbor_entail_wit_2_split_goal_1.
Qed.
