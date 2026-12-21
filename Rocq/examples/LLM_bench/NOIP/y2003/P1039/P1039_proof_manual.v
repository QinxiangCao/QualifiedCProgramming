From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1039 Require Import P1039_goal.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1039 Require Import P1039_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1039.P1039_lib.
Local Open Scope sac.

Lemma proof_of_p1039_is_possible_entail_wit_1_split_goal_1 : p1039_is_possible_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH11 i ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_1_split_goal_2 : p1039_is_possible_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NoConflict.
  intros person Hperson.
  lia.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_1_split_goal_3 : p1039_is_possible_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_1_split_goal_4 : p1039_is_possible_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_1 : p1039_is_possible_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1039_is_possible_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_p1039_is_possible_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_p1039_is_possible_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_p1039_is_possible_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_2_split_goal_1 : p1039_is_possible_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); reflexivity.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_2_split_goal_2 : p1039_is_possible_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); reflexivity.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_2 : p1039_is_possible_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1039_is_possible_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_p1039_is_possible_entail_wit_2_split_goal_2.

Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_1 : p1039_is_possible_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hindex : 0 <= i < Zlength rows) by lia.
  assert (Hspeaker : Z.eqb (Znth 0 (Znth i rows (@inhabitant (list Z) _)) 0) person = true)
    by (apply Z.eqb_eq; assumption).
  assert (Htest : TestimonyTrue guilty day (Znth i rows (@inhabitant (list Z) _)) = true).
  {
    unfold TestimonyTrue.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        let Hcomparison := fresh in
        first [assert (Hcomparison : Z.eqb a b = true) by (apply Z.eqb_eq; lia)
              | assert (Hcomparison : Z.eqb a b = false) by (apply Z.eqb_neq; lia)];
        rewrite Hcomparison; clear Hcomparison; cbn beta iota zeta
    end.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray2.full statements statement_count 3 rows).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite (said_extend__scan_step rows i (@inhabitant (list Z) _)) by exact Hindex;
      rewrite Hspeaker, Htest; cbn [andb Bool.eqb];
      first [rewrite Bool.orb_true_r; reflexivity
            | rewrite Bool.orb_false_r; assumption].
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_2 : p1039_is_possible_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hindex : 0 <= i < Zlength rows) by lia.
  assert (Hspeaker : Z.eqb (Znth 0 (Znth i rows (@inhabitant (list Z) _)) 0) person = true)
    by (apply Z.eqb_eq; assumption).
  assert (Htest : TestimonyTrue guilty day (Znth i rows (@inhabitant (list Z) _)) = true).
  {
    unfold TestimonyTrue.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        let Hcomparison := fresh in
        first [assert (Hcomparison : Z.eqb a b = true) by (apply Z.eqb_eq; lia)
              | assert (Hcomparison : Z.eqb a b = false) by (apply Z.eqb_neq; lia)];
        rewrite Hcomparison; clear Hcomparison; cbn beta iota zeta
    end.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray2.full statements statement_count 3 rows).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite (said_extend__scan_step rows i (@inhabitant (list Z) _)) by exact Hindex;
      rewrite Hspeaker, Htest; cbn [andb Bool.eqb];
      first [rewrite Bool.orb_true_r; reflexivity
            | rewrite Bool.orb_false_r; assumption].
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_3 : p1039_is_possible_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hindex : 0 <= i < Zlength rows) by lia.
  assert (Hspeaker : Z.eqb (Znth 0 (Znth i rows (@inhabitant (list Z) _)) 0) person = true)
    by (apply Z.eqb_eq; assumption).
  assert (Htest : TestimonyTrue guilty day (Znth i rows (@inhabitant (list Z) _)) = true).
  {
    unfold TestimonyTrue.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        let Hcomparison := fresh in
        first [assert (Hcomparison : Z.eqb a b = true) by (apply Z.eqb_eq; lia)
              | assert (Hcomparison : Z.eqb a b = false) by (apply Z.eqb_neq; lia)];
        rewrite Hcomparison; clear Hcomparison; cbn beta iota zeta
    end.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray2.full statements statement_count 3 rows).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite (said_extend__scan_step rows i (@inhabitant (list Z) _)) by exact Hindex;
      rewrite Hspeaker, Htest; cbn [andb Bool.eqb];
      first [rewrite Bool.orb_true_r; reflexivity
            | rewrite Bool.orb_false_r; assumption].
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_4 : p1039_is_possible_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hindex : 0 <= i < Zlength rows) by lia.
  assert (Hspeaker : Z.eqb (Znth 0 (Znth i rows (@inhabitant (list Z) _)) 0) person = true)
    by (apply Z.eqb_eq; assumption).
  assert (Htest : TestimonyTrue guilty day (Znth i rows (@inhabitant (list Z) _)) = false).
  {
    unfold TestimonyTrue.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        let Hcomparison := fresh in
        first [assert (Hcomparison : Z.eqb a b = true) by (apply Z.eqb_eq; lia)
              | assert (Hcomparison : Z.eqb a b = false) by (apply Z.eqb_neq; lia)];
        rewrite Hcomparison; clear Hcomparison; cbn beta iota zeta
    end.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray2.full statements statement_count 3 rows).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite (said_extend__scan_step rows i (@inhabitant (list Z) _)) by exact Hindex;
      rewrite Hspeaker, Htest; cbn [andb Bool.eqb];
      first [rewrite Bool.orb_true_r; reflexivity
            | rewrite Bool.orb_false_r; assumption].
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_5 : p1039_is_possible_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hindex : 0 <= i < Zlength rows) by lia.
  assert (Hspeaker : Z.eqb (Znth 0 (Znth i rows (@inhabitant (list Z) _)) 0) person = true)
    by (apply Z.eqb_eq; assumption).
  assert (Htest : TestimonyTrue guilty day (Znth i rows (@inhabitant (list Z) _)) = false).
  {
    unfold TestimonyTrue.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        let Hcomparison := fresh in
        first [assert (Hcomparison : Z.eqb a b = true) by (apply Z.eqb_eq; lia)
              | assert (Hcomparison : Z.eqb a b = false) by (apply Z.eqb_neq; lia)];
        rewrite Hcomparison; clear Hcomparison; cbn beta iota zeta
    end.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray2.full statements statement_count 3 rows).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite (said_extend__scan_step rows i (@inhabitant (list Z) _)) by exact Hindex;
      rewrite Hspeaker, Htest; cbn [andb Bool.eqb];
      first [rewrite Bool.orb_true_r; reflexivity
            | rewrite Bool.orb_false_r; assumption].
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_6 : p1039_is_possible_entail_wit_3_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hindex : 0 <= i < Zlength rows) by lia.
  assert (Hspeaker : Z.eqb (Znth 0 (Znth i rows (@inhabitant (list Z) _)) 0) person = true)
    by (apply Z.eqb_eq; assumption).
  assert (Htest : TestimonyTrue guilty day (Znth i rows (@inhabitant (list Z) _)) = false).
  {
    unfold TestimonyTrue.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        let Hcomparison := fresh in
        first [assert (Hcomparison : Z.eqb a b = true) by (apply Z.eqb_eq; lia)
              | assert (Hcomparison : Z.eqb a b = false) by (apply Z.eqb_neq; lia)];
        rewrite Hcomparison; clear Hcomparison; cbn beta iota zeta
    end.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray2.full statements statement_count 3 rows).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite (said_extend__scan_step rows i (@inhabitant (list Z) _)) by exact Hindex;
      rewrite Hspeaker, Htest; cbn [andb Bool.eqb];
      first [rewrite Bool.orb_true_r; reflexivity
            | rewrite Bool.orb_false_r; assumption].
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_7_split_goal_1 : p1039_is_possible_entail_wit_3_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (said_extend_other__scan_step rows i (@inhabitant (list Z) _)) by assumption.
  assumption.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_7_split_goal_2 : p1039_is_possible_entail_wit_3_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (said_extend_other__scan_step rows i (@inhabitant (list Z) _)) by assumption.
  assumption.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_3_7 : p1039_is_possible_entail_wit_3_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1039_is_possible_entail_wit_3_7_split_goal_1.
  Goal_apply proof_of_p1039_is_possible_entail_wit_3_7_split_goal_2.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_4_1 : p1039_is_possible_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hscan : sublist 0 i rows = rows).
  { apply completed_prefix__count_step. lia. }
  rewrite Hscan in *.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial;
    try assumption; try lia;
    try (rewrite extend_forced_count__count_step by lia; lia).
  apply extend_no_conflict__count_step; try assumption; try lia.
  left. destruct (Said rows guilty day person 1); simpl in *; congruence.
Qed.

Lemma proof_of_p1039_is_possible_entail_wit_4_2 : p1039_is_possible_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros.
  assert (Hscan : sublist 0 i rows = rows).
  { apply completed_prefix__count_step. lia. }
  rewrite Hscan in *.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial;
    try assumption; try lia;
    try (rewrite extend_forced_count__count_step by lia; lia).
  apply extend_no_conflict__count_step; try assumption; try lia.
  right. destruct (Said rows guilty day person 0); simpl in *; congruence.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_1_split_goal_1 : p1039_is_possible_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hworld.
  pose proof (liar_number_bounds__feasibility rows person_count liar_count
    guilty day ltac:(lia) Hworld).
  assert (person = person_count) by lia. subst person.
  lia.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_1 : p1039_is_possible_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1039_is_possible_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_2 : p1039_is_possible_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength statements statement_count 3 rows).
  Intros_p Hlength.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try reflexivity.
  assert (person = person_count) by lia. subst person.
  apply feasible_from_counts__feasibility.
  - lia.
  - apply Forall_forall. intros row Hin.
    apply In_nth with (d := (@inhabitant (list Z) _)) in Hin.
    destruct Hin as [i [Hi <-]].
    replace (nth i rows (@inhabitant (list Z) _))
      with (Znth (Z.of_nat i) rows (@inhabitant (list Z) _)).
    + apply PreH17. rewrite Zlength_correct in Hlength. lia.
    + unfold Znth. now rewrite Nat2Z.id.
  - assumption.
  - lia.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_3_split_goal_1 : p1039_is_possible_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hworld.
  pose proof (liar_number_bounds__feasibility rows person_count liar_count
    guilty day ltac:(lia) Hworld).
  assert (person = person_count) by lia. subst person.
  lia.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_3 : p1039_is_possible_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1039_is_possible_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_4_split_goal_1 : p1039_is_possible_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Htrue : Said (sublist 0 i rows) guilty day person 1 = true).
  { destruct (Said (sublist 0 i rows) guilty day person 1);
      [reflexivity | cbn [Z.b2z] in *; congruence]. }
  assert (Hfalse : Said (sublist 0 i rows) guilty day person 0 = true).
  { destruct (Said (sublist 0 i rows) guilty day person 0);
      [reflexivity | cbn [Z.b2z] in *; congruence]. }
  unfold Said in Htrue, Hfalse.
  apply existsb_exists in Htrue as (true_row & Hin_true & Htrue).
  apply existsb_exists in Hfalse as (false_row & Hin_false & Hfalse).
  apply Bool.andb_true_iff in Htrue as [Hspeaker_true Htrue].
  apply Bool.andb_true_iff in Hfalse as [Hspeaker_false Hfalse].
  apply Z.eqb_eq in Hspeaker_true, Hspeaker_false.
  pose proof (proj1 (Bool.eqb_true_iff (TestimonyTrue guilty day true_row) true)
    Htrue) as Htestimony_true.
  pose proof (proj1 (Bool.eqb_true_iff (TestimonyTrue guilty day false_row) false)
    Hfalse) as Htestimony_false.
  assert (Hprefix : forall row, In row (sublist 0 i rows) -> In row rows).
  { intros row Hin.
    change (In row (firstn (Z.to_nat i) rows)) in Hin.
    rewrite <- (firstn_skipn (Z.to_nat i) rows).
    apply in_or_app; now left. }
  intros (chosen & _ & Hall).
  rewrite Forall_forall in Hall.
  pose proof (Hall true_row (Hprefix true_row Hin_true)) as Hchosen_true.
  pose proof (Hall false_row (Hprefix false_row Hin_false)) as Hchosen_false.
  rewrite Hspeaker_true, Htestimony_true in Hchosen_true.
  rewrite Hspeaker_false, Htestimony_false in Hchosen_false.
  cbn [negb] in Hchosen_true, Hchosen_false.
  rewrite Hchosen_true in Hchosen_false.
  discriminate.
Qed.

Lemma proof_of_p1039_is_possible_return_wit_4 : p1039_is_possible_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1039_is_possible_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_P1039_entail_wit_1_split_goal_1 : P1039_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DetectiveResult.
  left; split; [reflexivity | intros g Hg; lia].
Qed.

Lemma proof_of_P1039_entail_wit_1 : P1039_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1039_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_P1039_entail_wit_2_split_goal_1 : P1039_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DaysExcluded.
  intros d Hd; lia.
Qed.

Lemma proof_of_P1039_entail_wit_2 : P1039_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1039_entail_wit_2_split_goal_1.

Qed.

Lemma proof_of_P1039_entail_wit_3_split_goal_1 : P1039_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DaysExcluded.
  intros d Hd.
  match goal with
  | Hprior : DaysExcluded _ _ _ _ ?current |- _ =>
      destruct (Z.eq_dec d current) as [-> | Hneq];
      [assumption | apply Hprior; lia]
  end.
Qed.

Lemma proof_of_P1039_entail_wit_3 : P1039_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1039_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_P1039_entail_wit_4_1_split_goal_1 : P1039_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : DetectiveResult _ _ _ _ _ |- _ => rename H into Hprevious end.
  unfold DetectiveResult in Hprevious |- *.
  destruct Hprevious as [[_ Hexcluded] | [[Hmultiple _] | [Hvalid _]]]; try lia.
  right. right.
  split; [lia |].
  split.
  - exists day. split; [lia | assumption].
  - intros candidate Hcandidate Hpossible.
    destruct (Z.eq_dec candidate guilty) as [Heq | Hneq]; [exact Heq |].
    exfalso. exact (Hexcluded candidate ltac:(lia) Hpossible).
Qed.

Lemma proof_of_P1039_entail_wit_4_1 : P1039_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1039_entail_wit_4_1_split_goal_1.

Qed.

Lemma proof_of_P1039_entail_wit_4_2_split_goal_1 : P1039_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (~ PossibleCulprit rows person_count liar_count guilty) as Hcurrent.
  {
    intros [candidate_day [Hday Hfeasible]].
    match goal with H : DaysExcluded _ _ _ _ _ |- _ =>
      exact (H candidate_day ltac:(lia) Hfeasible)
    end.
  }
  match goal with H : DetectiveResult _ _ _ _ _ |- _ => rename H into Hprevious end.
  unfold DetectiveResult in Hprevious |- *.
  destruct Hprevious as [[Hnone Hexcluded] | [[Hmultiple _] | [Hvalid [Hpossible Hunique]]]];
    try lia.
  - left. split; [exact Hnone |].
    intros candidate Hcandidate.
    destruct (Z.eq_dec candidate guilty) as [-> | Hneq].
    + exact Hcurrent.
    + apply Hexcluded. lia.
  - right. right.
    split; [lia |].
    split; [exact Hpossible |].
    intros candidate Hcandidate Hcandidate_possible.
    destruct (Z.eq_dec candidate guilty) as [-> | Hneq].
    + contradiction.
    + apply Hunique; [lia | exact Hcandidate_possible].
Qed.

Lemma proof_of_P1039_entail_wit_4_2 : P1039_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1039_entail_wit_4_2_split_goal_1.

Qed.

Lemma proof_of_P1039_return_wit_1_split_goal_1 : P1039_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (guilty = person_count) by lia.
  subst guilty.
  assumption.
Qed.

Lemma proof_of_P1039_return_wit_1 : P1039_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1039_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_P1039_return_wit_2_split_goal_1 : P1039_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : DetectiveResult _ _ _ _ _ |- _ => rename H into Hprevious end.
  unfold DetectiveResult in Hprevious |- *.
  destruct Hprevious as [[Hnone _] | [[Hmultiple _] | [Hvalid [Hpossible _]]]];
    try lia.
  right. left. split; [reflexivity |].
  exists result, guilty.
  split; [lia |].
  split; [lia |].
  split; [lia |].
  split; [exact Hpossible |].
  exists day. split; [lia | assumption].
Qed.

Lemma proof_of_P1039_return_wit_2 : P1039_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1039_return_wit_2_split_goal_1.
Qed.

