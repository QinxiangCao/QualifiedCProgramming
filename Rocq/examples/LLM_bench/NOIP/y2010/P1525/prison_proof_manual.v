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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1525 Require Import prison_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1525 Require Import prison_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1525.prison_lib.
Local Open Scope sac.

Lemma proof_of_dsu_initialize_entail_wit_1_split_goal_1 : dsu_initialize_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_dsu_initialize_entail_wit_1 : dsu_initialize_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dsu_initialize_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_dsu_initialize_return_wit_1 : dsu_initialize_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_Zlength parent length pl).
  Intros_p Hp.
  prop_apply_p (IntArray.full_Zlength size length sl).
  Intros_p Hs.
  Exists pl sl pl.
  split_pure_spatial.
  - cancel (IntArray.full parent length pl).
    cancel (IntArray.full size length sl).
  - split_pures.
    + dump_pre_spatial.
      apply (initialized_sized__dsu_initialize pl sl length); try assumption.
      intros x Hx. apply PreH6. lia.
    + dump_pre_spatial. intros x Hx. apply (proj1 (PreH6 x ltac:(lia))).
Qed.

Lemma proof_of_dsu_find_entail_wit_1_split_goal_1 : dsu_find_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH6 as [_ HF]. specialize (HF vertex ltac:(lia)).
  destruct HF as [[? ?] _]. lia.
Qed.

Lemma proof_of_dsu_find_entail_wit_1_split_goal_2 : dsu_find_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH6 as [_ HF]. specialize (HF vertex ltac:(lia)).
  destruct HF as [[? ?] _]. lia.
Qed.

Lemma proof_of_dsu_find_entail_wit_1 : dsu_find_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dsu_find_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_dsu_find_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_dsu_find_entail_wit_2 : dsu_find_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent length pl).
  Intros_p Hlen.
  Exists rl next (Znth next pl 0).
  assert (Hnext : 0 <= Znth next pl 0 < length).
  { destruct PreH12 as [_ HF]. specialize (HF next ltac:(lia)).
    destruct HF as [[? ?] _]. lia. }
  assert (Hroot : Znth next rl 0 = Znth vertex rl 0).
  { destruct PreH12 as [_ HF]. specialize (HF current ltac:(lia)).
    rewrite PreH10. rewrite <- PreH11. tauto. }
  entailer_with ltac:(lia || assumption).
Qed.

Lemma proof_of_dsu_find_return_wit_1_split_goal_1 : dsu_find_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : rl_2 = rl) by (eapply forest_unique__dsu_find; eauto).
  subst rl_2.
  destruct (Z_lt_dec current (Zlength pl)) as [Hin|Hout].
  - destruct PreH12 as [_ HF]. specialize (HF current ltac:(lia)).
    destruct HF as [_ [_ [_ [_ [Hfix _]]]]].
    specialize (Hfix ltac:(lia)). congruence.
  - assert (Hnth : Znth current pl 0 = 0).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hout. lia. }
    assert (HC : current = 0) by lia. subst current.
    assert (HL : Zlength rl = 0).
    { destruct PreH12 as [HL _]. pose proof (Zlength_nonneg pl). lia. }
    assert (HV : Znth vertex rl 0 = 0).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in HL. lia. }
    congruence.
Qed.

Lemma proof_of_dsu_find_return_wit_1 : dsu_find_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dsu_find_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_dsu_unite_safety_wit_1_split_goal_1 : dsu_unite_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength size length sl).
  Intros_p Hsl_length.
  destruct PreH17 as [Hforest [Hlength Hsizes]].
  assert (Hpl_length : Zlength pl = length) by lia.
  pose proof (Hsizes retval ltac:(lia)) as Hsize_u.
  pose proof (Hsizes retval_2 ltac:(lia)) as Hsize_v.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_dsu_unite_safety_wit_1_split_goal_2 : dsu_unite_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength size length sl).
  Intros_p Hsl_length.
  destruct PreH17 as [Hforest [Hlength Hsizes]].
  assert (Hpl_length : Zlength pl = length) by lia.
  pose proof (Hsizes retval ltac:(lia)) as Hsize_u.
  pose proof (Hsizes retval_2 ltac:(lia)) as Hsize_v.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_dsu_unite_safety_wit_1 : dsu_unite_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dsu_unite_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_dsu_unite_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_dsu_unite_safety_wit_2_split_goal_1 : dsu_unite_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength size length sl).
  Intros_p Hsl_length.
  destruct PreH17 as [Hforest [Hlength Hsizes]].
  assert (Hpl_length : Zlength pl = length) by lia.
  pose proof (Hsizes retval ltac:(lia)) as Hsize_u.
  pose proof (Hsizes retval_2 ltac:(lia)) as Hsize_v.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_dsu_unite_safety_wit_2_split_goal_2 : dsu_unite_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength size length sl).
  Intros_p Hsl_length.
  destruct PreH17 as [Hforest [Hlength Hsizes]].
  assert (Hpl_length : Zlength pl = length) by lia.
  pose proof (Hsizes retval ltac:(lia)) as Hsize_u.
  pose proof (Hsizes retval_2 ltac:(lia)) as Hsize_v.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_dsu_unite_safety_wit_2 : dsu_unite_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dsu_unite_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_dsu_unite_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_dsu_unite_return_wit_1 : dsu_unite_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent length (replace_Znth retval retval_2 pl)).
  Intros_p Lp. rewrite Zlength_replace_Znth in Lp.
  pose proof (proj1 PreH17) as F.
  assert (S : PrisonSized (replace_Znth retval retval_2 pl)
    (replace_Znth retval_2 (Znth retval sl 0 + Znth retval_2 sl 0) sl)
    (map (fun t => if Z.eq_dec t retval then retval_2 else t) rl)).
  { apply sized_union__dsu_merge; auto; lia. }
  assert (M : forall rl_2, PrisonSized pl sl rl_2 ->
    PrisonMerge rl_2 (map (fun t => if Z.eq_dec t retval then retval_2 else t) rl)
      length u v).
  { intros rl_2 Sr. assert (E : rl_2 = rl).
    { eapply forest_root_unique__dsu_merge; [exact (proj1 Sr)|exact F]. }
    subst rl_2. assert (Lr : Zlength rl = length) by (destruct F; lia).
    rewrite <- Lr. apply merge_relabel__dsu_merge; try lia; auto.
    - destruct F as [_ FF]. destruct (FF retval ltac:(lia)) as [_ [_ [_ [_ [Root _]]]]]. auto.
    - destruct F as [_ FF]. destruct (FF retval_2 ltac:(lia)) as [_ [_ [_ [_ [Root _]]]]]. auto.
    - symmetry. apply PreH7. exact F.
    - symmetry. apply PreH3. exact F. }
  Exists (replace_Znth retval retval_2 pl)
    (replace_Znth retval_2 (Znth retval sl 0 + Znth retval_2 sl 0) sl)
    (map (fun t => if Z.eq_dec t retval then retval_2 else t) rl).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_dsu_unite_return_wit_2 : dsu_unite_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent length (replace_Znth retval_2 retval pl)).
  Intros_p Lp. rewrite Zlength_replace_Znth in Lp.
  pose proof (proj1 PreH17) as F.
  assert (S : PrisonSized (replace_Znth retval_2 retval pl)
    (replace_Znth retval (Znth retval sl 0 + Znth retval_2 sl 0) sl)
    (map (fun t => if Z.eq_dec t retval_2 then retval else t) rl)).
  { replace (Znth retval sl 0 + Znth retval_2 sl 0)
      with (Znth retval_2 sl 0 + Znth retval sl 0) by lia.
    apply sized_union__dsu_merge; auto; lia. }
  assert (M : forall rl_2, PrisonSized pl sl rl_2 ->
    PrisonMerge rl_2 (map (fun t => if Z.eq_dec t retval_2 then retval else t) rl)
      length u v).
  { intros rl_2 Sr. assert (E : rl_2 = rl).
    { eapply forest_root_unique__dsu_merge; [exact (proj1 Sr)|exact F]. }
    subst rl_2. assert (Lr : Zlength rl = length) by (destruct F; lia).
    apply merge_sym__dsu_merge. rewrite <- Lr.
    apply merge_relabel__dsu_merge; try lia; auto.
    - destruct F as [_ FF]. destruct (FF retval_2 ltac:(lia)) as [_ [_ [_ [_ [Root _]]]]]. auto.
    - destruct F as [_ FF]. destruct (FF retval ltac:(lia)) as [_ [_ [_ [_ [Root _]]]]]. auto.
    - symmetry. apply PreH3. exact F.
    - symmetry. apply PreH7. exact F. }
  Exists (replace_Znth retval_2 retval pl)
    (replace_Znth retval (Znth retval sl 0 + Znth retval_2 sl 0) sl)
    (map (fun t => if Z.eq_dec t retval_2 then retval else t) rl).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_dsu_unite_return_wit_3 : dsu_unite_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent length pl).
  Intros_p Lp.
  pose proof (proj1 PreH16) as F.
  assert (M : forall rl_2, PrisonSized pl sl rl_2 -> PrisonMerge rl_2 rl length u v).
  { intros rl_2 Sr. assert (E : rl_2 = rl).
    { eapply forest_root_unique__dsu_merge; [exact (proj1 Sr)|exact F]. }
    subst rl_2. pose proof (PreH2 rl F) as Rv. pose proof (PreH6 rl F) as Ru.
    unfold PrisonMerge. split; [destruct F; lia|]. split; [destruct F; lia|].
    intros x y Bx By. intuition congruence. }
  Exists pl sl rl. split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_dsu_unite_partial_solve_wit_1_pure : dsu_unite_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists rl.
  split_pures; dump_pre_spatial; try lia.
  exact (proj1 PreH7).
Qed.

Lemma proof_of_dsu_unite_partial_solve_wit_2_pure : dsu_unite_partial_solve_wit_2_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists rl.
  split_pures; dump_pre_spatial; try lia.
  exact (proj1 PreH11).
Qed.

Lemma proof_of_prison_feasible_safety_wit_5_split_goal_1 : prison_feasible_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_safety_wit_5_split_goal_2 : prison_feasible_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_safety_wit_5 : prison_feasible_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_feasible_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_prison_feasible_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_prison_feasible_safety_wit_6_split_goal_1 : prison_feasible_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_safety_wit_6_split_goal_2 : prison_feasible_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_safety_wit_6 : prison_feasible_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_feasible_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_prison_feasible_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_prison_feasible_entail_wit_1 : prison_feasible_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists pl sl rl (2*n) 0.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  apply classes_initial__class_transition; assumption || lia.
Qed.

Lemma proof_of_prison_feasible_entail_wit_2_1 : prison_feasible_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HF : PrisonForest pl rl).
  { match goal with H : PrisonSized pl sl rl |- _ => exact (proj1 H) end. }
  assert (Hru : retval = Znth (Znth edge ll 0) rl 0) by eauto.
  assert (Hrv : retval_2 = Znth (Znth edge rr 0) rl 0) by eauto.
  assert (HM1 : PrisonMerge rl rl1 length (Znth edge ll 0) (Znth edge rr 0+n)) by eauto.
  assert (HM2 : PrisonMerge rl1 rl1_2 length (Znth edge ll 0+n) (Znth edge rr 0)) by eauto.
  assert (Hclasses : PrisonClasses ll rr ww rl1_2 n (edge+1) threshold).
  { replace length with (2*n) in * by lia.
    eapply classes_append_heavy__class_transition with (old:=rl) (mid:=rl1) (m:=m);
      try assumption; try lia; try congruence.
    intros i Hi. match goal with H : forall i : Z, 0 <= i < m -> _ |- _ =>
      specialize (H i Hi); tauto end. }
  Exists pl1_2 sl1_2 rl1_2 length (edge+1).
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; assumption || lia.
Qed.

Lemma proof_of_prison_feasible_entail_wit_2_2 : prison_feasible_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists pl sl rl length (edge+1).
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  apply classes_append_light__class_transition; assumption.
Qed.

Lemma proof_of_prison_feasible_return_wit_1 : prison_feasible_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength weight m ww). Intros_p Hw.
  assert (Hedge : edge = m) by lia.
  assert (Hfeasible : PrisonFeasible ll rr ww n threshold).
  { apply (classes_feasible__feasibility_result ll rr ww rl n m threshold).
    - lia.
    - exact Hw.
    - intros i Hi. pose proof (PreH11 i Hi). tauto.
    - rewrite <- Hedge. exact PreH13. }
  Exists pl sl. rewrite PreH6.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_prison_feasible_return_wit_2 : prison_feasible_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength weight m ww). Intros_p Hw.
  assert (Hforest : PrisonForest pl rl) by (exact (proj1 PreH22)).
  pose proof (PreH2 rl Hforest) as Hrroot.
  pose proof (PreH6 rl Hforest) as Hlroot.
  assert (Hnot : ~ PrisonFeasible ll rr ww n threshold).
  { apply (equal_roots_infeasible__feasibility_result ll rr ww rl n m threshold edge).
    - lia.
    - exact Hw.
    - lia.
    - intros i Hi. pose proof (PreH21 i Hi). tauto.
    - exact PreH23.
    - congruence.
    - lia. }
  Exists pl sl. rewrite PreH16.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_5_pure : prison_feasible_partial_solve_wit_5_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists rl.
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  match goal with H : PrisonSized _ _ rl |- _ =>
    pose proof (proj1 H) as Hforest
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_6_pure : prison_feasible_partial_solve_wit_6_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists rl.
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  match goal with H : PrisonSized _ _ rl |- _ =>
    pose proof (proj1 H) as Hforest
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_1 : prison_feasible_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_2 : prison_feasible_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_3 : prison_feasible_partial_solve_wit_7_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_4 : prison_feasible_partial_solve_wit_7_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_7_pure : prison_feasible_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_2.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_3.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_7_pure_split_goal_4.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_1 : prison_feasible_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_2 : prison_feasible_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_3 : prison_feasible_partial_solve_wit_8_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_4 : prison_feasible_partial_solve_wit_8_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : forall i : Z, 0 <= i /\ i < _ -> _ |- _ =>
      specialize (H edge ltac:(lia))
  end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prison_feasible_partial_solve_wit_8_pure : prison_feasible_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_2.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_3.
  - Goal_apply proof_of_prison_feasible_partial_solve_wit_8_pure_split_goal_4.
Qed.

Lemma proof_of_prison_conflicts_safety_wit_3_split_goal_1 : prison_conflicts_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_pos (high - low) 2 ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hq1 : (high - low) / 2 <= high - low).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_prison_conflicts_safety_wit_3_split_goal_2 : prison_conflicts_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_pos (high - low) 2 ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hq1 : (high - low) / 2 <= high - low).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_prison_conflicts_safety_wit_3 : prison_conflicts_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_conflicts_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_prison_conflicts_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_prison_conflicts_safety_wit_8_split_goal_1 : prison_conflicts_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_pos (high - low) 2 ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hq1 : (high - low) / 2 <= high - low).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_prison_conflicts_safety_wit_8_split_goal_2 : prison_conflicts_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_pos (high - low) 2 ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hq1 : (high - low) / 2 <= high - low).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_prison_conflicts_safety_wit_8 : prison_conflicts_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_conflicts_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_prison_conflicts_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_1_split_goal_1 : prison_conflicts_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_prison_conflicts_entail_wit_1_split_goal_2 : prison_conflicts_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PrisonFeasible.
  exists (repeat false (Z.to_nat n)).
  split.
  - rewrite Zlength_correct, repeat_length, Z2Nat.id; lia.
  - intros i Hi Hheavy.
    rewrite PreH3 in Hi.
    specialize (PreH10 i Hi). lia.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_1 : prison_conflicts_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_conflicts_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_prison_conflicts_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_1_split_goal_1 : prison_conflicts_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.quot_le_upper_bound (high-low) 2 (high-low) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_1_split_goal_2 : prison_conflicts_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.quot_pos (high-low) 2 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_1 : prison_conflicts_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_conflicts_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_prison_conflicts_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_2_split_goal_1 : prison_conflicts_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hfeasible. apply (PreH10 PreH6).
  destruct Hfeasible as [color [Hlen Hedges]].
  exists color. split; [exact Hlen|].
  intros edge Hedge Hheavy. apply Hedges; [exact Hedge|lia].
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_2_split_goal_2 : prison_conflicts_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.quot_lt_upper_bound (high-low) 2 (high-low) ltac:(lia) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_2_split_goal_3 : prison_conflicts_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.quot_pos (high-low) 2 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_prison_conflicts_entail_wit_2_2 : prison_conflicts_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_conflicts_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_prison_conflicts_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_prison_conflicts_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_prison_conflicts_return_wit_1_split_goal_1 : prison_conflicts_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (low = high) by lia. subst high.
  apply least_feasible_optimum__minimax_result; auto; lia.
Qed.

Lemma proof_of_prison_conflicts_return_wit_1 : prison_conflicts_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prison_conflicts_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_prison_conflicts_partial_solve_wit_1_pure_split_goal_1 : prison_conflicts_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_pos (high - low) 2 ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hq1 : (high - low) / 2 <= high - low).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_prison_conflicts_partial_solve_wit_1_pure_split_goal_2 : prison_conflicts_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_pos (high - low) 2 ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hq1 : (high - low) / 2 <= high - low).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.

Lemma proof_of_prison_conflicts_partial_solve_wit_1_pure : prison_conflicts_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prison_conflicts_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_prison_conflicts_partial_solve_wit_1_pure_split_goal_2.
Qed.

Lemma proof_of_dsu_initialize_entail_wit_2_split_goal_1 : dsu_initialize_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth in PreH1, PreH2.
  destruct (Z.eq_dec x vertex) as [->|Hx].
  - rewrite !Znth_replace_Znth_Same by lia. split; reflexivity.
  - rewrite !Znth_replace_Znth_Diff by lia. apply PreH8. lia.
Qed.

Lemma proof_of_dsu_initialize_entail_wit_2 : dsu_initialize_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dsu_initialize_entail_wit_2_split_goal_1.
Qed.
