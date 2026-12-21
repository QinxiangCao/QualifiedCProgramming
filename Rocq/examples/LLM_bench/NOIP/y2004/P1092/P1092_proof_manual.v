From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1092 Require Import P1092_c_program P1092_goal.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1092 Require Import P1092_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1092.P1092_lib.
Local Open Scope sac.

Lemma proof_of_assign_addend_entail_wit_1 : assign_addend_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  pose proof (PreH10 row column ltac:(lia)) as Hrange.
  rewrite <- (Znth_indep board row (@inhabitant (list Z) _) nil) in Hrange by lia.
  split_pure_spatial.
  - cancel (IntArray2.full letters 3 26 board).
    cancel (IntArray.full digits n partial).
    cancel (IntArray.full used n flags).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_assign_addend_entail_wit_2_split_goal_1 : assign_addend_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (trial_candidate_range__trial_loop n board partial candidate letter H ltac:(lia)).
  lia.
Qed.

Lemma proof_of_assign_addend_entail_wit_2_split_goal_2 : assign_addend_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlength : 0 <= letter < Zlength partial).
  { split; [lia|].
    destruct (Z_lt_ge_dec letter (Zlength partial)) as [Hlt | Hge]; [exact Hlt|].
    assert (Hzero : Znth letter partial 0 = 0).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hge. lia. }
    lia. }
  pose proof (Znth_indep partial letter (-1) 0 Hlength).
  assert (Hlower : -1 <= Znth letter partial (-1)).
  { exact (trial_lookup_bound__trial_loop (Z.le (-1)) partial letter (-1) PreH15 ltac:(lia)). }
  lia.
Qed.

Lemma proof_of_assign_addend_entail_wit_2 : assign_addend_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_assign_addend_entail_wit_2_split_goal_2.

Qed.

Lemma proof_of_assign_addend_entail_wit_5_1_split_goal_1 : assign_addend_entail_wit_5_1_split_goal_1.
Proof.
  unfold assign_addend_entail_wit_5_1_split_goal_1; intros.
  specialize (PreH25 candidate H).
  destruct (Z.eq_dec (Znth letter candidate (-1)) digit) as [Heq | Hneq]; [|lia].
  exfalso. apply (PreH2 candidate).
  destruct H as [Hsolution Hextends]. split; [exact Hsolution |].
  intros x Hx Hassigned.
  assert (Hxlen : x < Zlength partial).
  { destruct (Z_lt_ge_dec x (Zlength partial)); [assumption |].
    unfold Znth in Hassigned. rewrite nth_overflow in Hassigned.
    - lia.
    - pose proof (replace_length__carry_transition partial letter digit).
      rewrite !Zlength_correct in *. lia. }
  destruct (Z.eq_dec x letter) as [-> | Hdiff].
  - rewrite Znth_replace_Znth_Same by lia. exact Heq.
  - assert (Hsame : Znth x (replace_Znth letter digit partial) (-1) =
                    Znth x partial (-1)).
    { unfold Znth, replace_Znth.
      assert (Hneq : Z.to_nat x <> Z.to_nat letter) by lia.
      revert Hneq. generalize (Z.to_nat x), (Z.to_nat letter), partial.
      intros i j l. revert i j.
      induction l as [|v l IH]; intros [|i] [|j] Hneq; simpl;
        first [reflexivity | exfalso; apply Hneq; reflexivity | apply IH; lia]. }
    rewrite Hsame in Hassigned |- *. apply Hextends; assumption.
Qed.

Lemma proof_of_assign_addend_entail_wit_5_1_split_goal_2 : assign_addend_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (-1) with (Znth letter partial (-1)) at 1 by exact PreH18.
  apply trial_restore__trial_loop.
Qed.

Lemma proof_of_assign_addend_entail_wit_5_1_split_goal_3 : assign_addend_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace 0 with (Znth digit flags 0) at 1 by exact PreH3.
  apply trial_restore__trial_loop.
Qed.

Lemma proof_of_assign_addend_entail_wit_5_1 : assign_addend_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_assign_addend_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_assign_addend_entail_wit_5_1_split_goal_3.
Qed.

Lemma proof_of_assign_addend_entail_wit_6 : assign_addend_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  pose proof (PreH10 0 column ltac:(lia)) as Hletter0.
  pose proof (PreH10 1 column ltac:(lia)) as Hletter1.
  pose proof (PreH10 2 column ltac:(lia)) as Hletter2.
  pose proof (proj1 (proj2 PreH15)) as Haddends.
  pose proof (Haddends 0 ltac:(lia)) as Hdigit0.
  pose proof (Haddends 1 ltac:(lia)) as Hdigit1.
  unfold alphametic_digit, alphametic_letter in Hdigit0, Hdigit1.
  pose proof (alphametic_lookup_forall__row_guards _ partial
    (Znth column (Znth 0 board nil) 0) (-1) ltac:(lia) PreH13 ltac:(lia)) as Hhigh0.
  pose proof (alphametic_lookup_forall__row_guards _ partial
    (Znth column (Znth 1 board nil) 0) (-1) ltac:(lia) PreH13 ltac:(lia)) as Hhigh1.
  apply Z.ge_le_iff in Hhigh0, Hhigh1.
  rewrite <- (Znth_indep board 0 (@inhabitant (list Z) _) nil) in Hletter0, Hdigit0, Hhigh0 by lia.
  rewrite <- (Znth_indep board 1 (@inhabitant (list Z) _) nil) in Hletter1, Hdigit1, Hhigh1 by lia.
  rewrite <- (Znth_indep board 2 (@inhabitant (list Z) _) nil) in Hletter2 by lia.
  split_pure_spatial.
  - cancel (IntArray2.full letters 3 26 board).
    cancel (IntArray.full digits n partial).
    cancel (IntArray.full used n flags).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_assign_addend_entail_wit_7_split_goal_1 : assign_addend_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (alphametic_column_bounds__row_guards n partial
    (Znth column (Znth 0 board (@inhabitant (list Z) ltac:(assumption))) 0)
    (Znth column (Znth 1 board (@inhabitant (list Z) ltac:(assumption))) 0)
    carry ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as Hbounds.
  cbn zeta in Hbounds. lia.
Qed.

Lemma proof_of_assign_addend_entail_wit_7_split_goal_2 : assign_addend_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (alphametic_column_bounds__row_guards n partial
    (Znth column (Znth 0 board (@inhabitant (list Z) ltac:(assumption))) 0)
    (Znth column (Znth 1 board (@inhabitant (list Z) ltac:(assumption))) 0)
    carry ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as Hbounds.
  cbn zeta in Hbounds. lia.
Qed.

Lemma proof_of_assign_addend_entail_wit_7_split_goal_3 : assign_addend_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (alphametic_column_bounds__row_guards n partial
    (Znth column (Znth 0 board (@inhabitant (list Z) ltac:(assumption))) 0)
    (Znth column (Znth 1 board (@inhabitant (list Z) ltac:(assumption))) 0)
    carry ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as Hbounds.
  cbn zeta in Hbounds. lia.
Qed.

Lemma proof_of_assign_addend_entail_wit_7_split_goal_4 : assign_addend_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (alphametic_column_bounds__row_guards n partial
    (Znth column (Znth 0 board (@inhabitant (list Z) ltac:(assumption))) 0)
    (Znth column (Znth 1 board (@inhabitant (list Z) ltac:(assumption))) 0)
    carry ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as Hbounds.
  cbn zeta in Hbounds. lia.
Qed.

Lemma proof_of_assign_addend_entail_wit_7_split_goal_5 : assign_addend_entail_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply alphametic_lookup_unassigned__row_guards; eassumption.
Qed.

Lemma proof_of_assign_addend_entail_wit_7 : assign_addend_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_assign_addend_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_assign_addend_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_assign_addend_entail_wit_7_split_goal_4.
  - Goal_apply proof_of_assign_addend_entail_wit_7_split_goal_5.

Qed.

Lemma proof_of_assign_addend_return_wit_1 : assign_addend_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n
    (replace_Znth letter (-1) (replace_Znth letter digit partial))); Intros_p Hpartial.
  prop_apply_p (IntArray.full_Zlength used n
    (replace_Znth digit 0 (replace_Znth digit 1 flags))); Intros_p Hflags.
  rewrite !Zlength_replace_Znth in Hpartial, Hflags.
  rewrite (alphametic_restore__forced_remainder partial letter (-1) digit) by lia.
  rewrite (alphametic_restore__forced_remainder flags digit 0 1) by lia.
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  assert (Hrowlen : forall r, 0 <= r < 3 ->
    IntArray2.full letters 3 26 board |-- “ Zlength (Znth r board nil) = 26 ”).
  { intros r Hr.
    sep_apply (IntArray2.full_split_to_missing_i letters r 3 26 board Hr).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr letters 26 r) 26 (Znth r board nil)).
    Intros_p Hlength. dump_pre_spatial. exact Hlength. }
  prop_apply_p (Hrowlen 0 ltac:(lia)); Intros_p Hrow0.
  prop_apply_p (Hrowlen 1 ltac:(lia)); Intros_p Hrow1.
  prop_apply_p (Hrowlen 2 ltac:(lia)); Intros_p Hrow2.
  rewrite ?(Znth_indep board 0 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 1 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 2 (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hrows : forall r, 0 <= r < 3 -> n <= Zlength (Znth r board nil)).
  { intros r Hr. assert (r = 0 \/ r = 1 \/ r = 2) as [-> | [-> | ->]] by lia; lia. }
  assert (Hrange : forall r c, 0 <= r < 3 -> 0 <= c < n ->
      0 <= alphametic_letter board r c < n).
  { intros r c Hr Hc. unfold alphametic_letter.
    multimatch goal with H : forall _ _ : Z, _ |- _ => apply H; repeat split; lia end. }
  assert (Hprogress : AlphameticProgress n board column 2 carry partial)
    by (replace 2 with row by lia; assumption).
  split_pure_spatial.
  - cancel (IntArray2.full letters 3 26 board).
    cancel (IntArray.full digits n partial).
    cancel (IntArray.full used n flags).
  - split_pures.
    all: dump_pre_spatial.
    all: try reflexivity.
    intros candidate Hcandidate.
    pose proof (alphametic_candidate_forced_digit__forced_remainder n column
      board partial candidate carry ltac:(lia) ltac:(lia) ltac:(lia)
      Hrows Hrange Hprogress Hcandidate) as Hforced.
    unfold alphametic_digit, alphametic_letter in Hforced.

    assert (Hdigit : Znth letter candidate (-1) = digit) by (rewrite PreH15, PreH23, PreH19; exact Hforced).
    destruct Hcandidate as [Hspec Hext].
    apply (PreH2 candidate). split; [exact Hspec|].
    intros x Hx Hassigned.
    destruct (Z.eq_dec x letter) as [-> | Hdiff].
    + rewrite Znth_replace_Znth_Same by lia. exact Hdigit.
    + rewrite Znth_replace_Znth_Diff in Hassigned |- * by lia.
      apply Hext; assumption.
Qed.

Lemma proof_of_assign_addend_return_wit_2_split_goal_1 : assign_addend_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH2 as [Hfinal Hextends].
  split; [exact Hfinal |].
  intros x Hx Hassigned.
  assert (Hdiff : x <> letter).
  { intros ->. lia. }
  pose proof (znth_other__addend_calls partial x letter digit (-1)
    ltac:(lia) ltac:(lia) Hdiff) as Hkeep.
  rewrite <- Hkeep. apply Hextends; [exact Hx |].
  rewrite Hkeep. exact Hassigned.
Qed.

Lemma proof_of_assign_addend_return_wit_2 : assign_addend_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_assign_addend_return_wit_3 : assign_addend_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  assert (Hrowlen : forall r, 0 <= r < 3 ->
    IntArray2.full letters 3 26 board |-- “ Zlength (Znth r board nil) = 26 ”).
  { intros r Hr.
    sep_apply (IntArray2.full_split_to_missing_i letters r 3 26 board Hr).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr letters 26 r) 26 (Znth r board nil)).
    Intros_p Hlength. dump_pre_spatial. exact Hlength. }
  prop_apply_p (Hrowlen 0 ltac:(lia)); Intros_p Hrow0.
  prop_apply_p (Hrowlen 1 ltac:(lia)); Intros_p Hrow1.
  prop_apply_p (Hrowlen 2 ltac:(lia)); Intros_p Hrow2.
  rewrite ?(Znth_indep board 0 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 1 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 2 (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hrows : forall r, 0 <= r < 3 -> n <= Zlength (Znth r board nil)).
  { intros r Hr. assert (r = 0 \/ r = 1 \/ r = 2) as [-> | [-> | ->]] by lia; lia. }
  assert (Hrange : forall r c, 0 <= r < 3 -> 0 <= c < n ->
      0 <= alphametic_letter board r c < n).
  { intros r c Hr Hc. unfold alphametic_letter.
    multimatch goal with H : forall _ _ : Z, _ |- _ => apply H; repeat split; lia end. }
  assert (Hprogress : AlphameticProgress n board column 2 carry partial)
    by (replace 2 with row by lia; assumption).
  split_pure_spatial.
  - cancel (IntArray2.full letters 3 26 board).
    cancel (IntArray.full digits n partial).
    cancel (IntArray.full used n flags).
  - split_pures.
    all: dump_pre_spatial.
    all: try reflexivity.
    intros candidate Hcandidate.
    pose proof (alphametic_candidate_forced_digit__forced_remainder n column
      board partial candidate carry ltac:(lia) ltac:(lia) ltac:(lia)
      Hrows Hrange Hprogress Hcandidate) as Hforced.
    unfold alphametic_digit, alphametic_letter in Hforced.

    assert (Hdigit : Znth letter candidate (-1) = digit) by (rewrite PreH13, PreH21, PreH17; exact Hforced).
    destruct PreH36 as [_ Hused].
    destruct (Hused digit ltac:(lia)) as [[Hfree _] | [_ [x [Hx Hxvalue]]]];
      [contradiction|].
    destruct Hcandidate as [[Hlen [_ [Hnodup _]]] Hext].
    pose proof (Hext x Hx ltac:(lia)) as Hxfinal.
    assert (Hsame : x = letter).
    { eapply alphametic_nodup_indices__forced_remainder with (l := candidate);
        try eassumption; lia. }
    subst x. lia.
Qed.

Lemma proof_of_assign_addend_return_wit_5 : assign_addend_return_wit_5.
Proof.
  aggressive_pre_process; apply dump_spatial_left; assumption.
Qed.

Lemma proof_of_assign_addend_return_wit_6 : assign_addend_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n partial); Intros_p Hpartial.
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  assert (Hrowlen : forall r, 0 <= r < 3 ->
    IntArray2.full letters 3 26 board |-- “ Zlength (Znth r board nil) = 26 ”).
  { intros r Hr.
    sep_apply (IntArray2.full_split_to_missing_i letters r 3 26 board Hr).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr letters 26 r) 26 (Znth r board nil)).
    Intros_p Hlength. dump_pre_spatial. exact Hlength. }
  prop_apply_p (Hrowlen 0 ltac:(lia)); Intros_p Hrow0.
  prop_apply_p (Hrowlen 1 ltac:(lia)); Intros_p Hrow1.
  prop_apply_p (Hrowlen 2 ltac:(lia)); Intros_p Hrow2.
  rewrite ?(Znth_indep board 0 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 1 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 2 (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hrows : forall r, 0 <= r < 3 -> n <= Zlength (Znth r board nil)).
  { intros r Hr. assert (r = 0 \/ r = 1 \/ r = 2) as [-> | [-> | ->]] by lia; lia. }
  assert (Hrange : forall r c, 0 <= r < 3 -> 0 <= c < n ->
      0 <= alphametic_letter board r c < n).
  { intros r c Hr Hc. unfold alphametic_letter.
    multimatch goal with H : forall _ _ : Z, _ |- _ => apply H; repeat split; lia end. }
  assert (Hprogress : AlphameticProgress n board column 2 carry partial)
    by (replace 2 with row by lia; assumption).

  repeat match type of PreH1 with context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) in PreH1 by lia
  end.
  repeat match type of PreH2 with context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) in PreH2 by lia
  end.
  split_pure_spatial.
  - cancel (IntArray2.full letters 3 26 board).
    cancel (IntArray.full digits n partial).
    cancel (IntArray.full used n flags).
  - split_pures.
    all: dump_pre_spatial.
    all: try reflexivity.

    intros candidate Hcandidate.
    pose proof (alphametic_candidate_forced_digit__forced_remainder n column
      board partial candidate carry ltac:(lia) ltac:(lia) ltac:(lia)
      Hrows Hrange Hprogress Hcandidate) as Hforced.
    unfold alphametic_digit, alphametic_letter in Hforced.

    destruct Hcandidate as [_ Hext].
    pose proof (Hext (Znth column (Znth 2 board nil) 0)
      ltac:(lia) ltac:(lia)).
    apply PreH1. congruence.
Qed.

Lemma proof_of_assign_addend_return_wit_7_split_goal_1 : assign_addend_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hcandidate.
  pose proof (trial_candidate_range__trial_loop n board partial candidate letter Hcandidate ltac:(lia)).
  pose proof (PreH22 candidate Hcandidate).
  lia.
Qed.

Lemma proof_of_assign_addend_return_wit_7 : assign_addend_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_assign_addend_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_assign_addend_return_wit_8_split_goal_1 : assign_addend_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH2 as [Hspec Hextends].
  split; [exact Hspec|].
  intros x Hx Hassigned.
  assert (Hneq : letter <> x) by (intro Heq; subst x; lia).
  assert (HxLength : 0 <= x < Zlength partial).
  { split; [lia|].
    destruct (Z_lt_ge_dec x (Zlength partial)) as [Hlt | Hge]; [exact Hlt|].
    assert (Hdefault : Znth x partial (-1) = -1).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hge. lia. }
    lia. }
  assert (Hkeep : Znth x (replace_Znth letter digit partial) (-1) = Znth x partial (-1)).
  { destruct (Z_lt_ge_dec letter (Zlength partial)) as [Hlt | Hge].
    - apply Znth_replace_Znth_Diff; lia.
    - rewrite replace_Znth_nothing by lia. reflexivity. }
  rewrite <- Hkeep.
  apply Hextends; [exact Hx|rewrite Hkeep; exact Hassigned].
Qed.

Lemma proof_of_assign_addend_return_wit_8 : assign_addend_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_assign_addend_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_assign_addend_return_wit_10 : assign_addend_return_wit_10.
Proof.
  aggressive_pre_process; apply dump_spatial_left; assumption.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_3_pure_split_goal_1 : assign_addend_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n partial); Intros_p Hpartial.
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  dump_pre_spatial.
  match goal with H : AlphameticProgress n board column row carry partial |- _ =>
    destruct H as [Hsuffix [Hprior Hbalance]]
  end.
  split; [exact Hsuffix |]. split; [|exact Hbalance].
  intros r Hr. destruct (Z.eq_dec r row) as [-> | Hneq].
  - unfold alphametic_digit, alphametic_letter.
    rewrite <- (Znth_indep board row (@inhabitant (list Z) _) nil) by lia.
    match goal with H : letter = Znth column (Znth row board (@inhabitant (list Z) _)) 0 |- _ =>
      rewrite <- H
    end.
    rewrite (Znth_indep partial letter (-1) 0) by lia. lia.
  - apply Hprior; lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_3_pure : assign_addend_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_3_pure_split_goal_1.

Qed.

Lemma proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_1 : assign_addend_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply forall_replace__addend_calls; [assumption | first [lia | apply Z.ge_le_iff; lia]].
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_2 : assign_addend_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply forall_replace__addend_calls; [assumption | first [lia | apply Z.ge_le_iff; lia]].
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_3 : assign_addend_partial_solve_wit_7_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n (replace_Znth letter digit partial)); Intros_p Hpartial.
  prop_apply_p (IntArray.full_Zlength used n (replace_Znth digit 1 flags)); Intros_p Hflags.
  rewrite !Zlength_replace_Znth in Hpartial, Hflags by lia.
  dump_pre_spatial.
  eapply alphametic_write_used__addend_calls; try eassumption; lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_4 : assign_addend_partial_solve_wit_7_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n (replace_Znth letter digit partial)); Intros_p Hpartial.
  rewrite Zlength_replace_Znth in Hpartial by lia.
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  assert (Hrow : forall r, 0 <= r < 3 ->
    IntArray2.full letters 3 26 board |-- “ Zlength (Znth r board nil) = 26 ”).
  { intros r Hr.
    sep_apply (IntArray2.full_split_to_missing_i letters r 3 26 board Hr).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr letters 26 r) 26 (Znth r board nil)).
    Intros_p Hlen. dump_pre_spatial. exact Hlen. }
  prop_apply_p (Hrow 0 ltac:(lia)); Intros_p Hrow0.
  prop_apply_p (Hrow 1 ltac:(lia)); Intros_p Hrow1.
  prop_apply_p (Hrow 2 ltac:(lia)); Intros_p Hrow2.
  dump_pre_spatial.
  eapply assigned_update_progress__addend_calls; try eassumption; try lia.
  - intros r Hr. assert (r = 0 \/ r = 1 \/ r = 2) as [-> | [-> | ->]] by lia; lia.
  - intros r k Hr Hk. unfold alphametic_letter.
    multimatch goal with H : forall _ _ : Z, _ |- _ =>
      specialize (H r k ltac:(lia)); lia
    end.
  - unfold alphametic_letter.
    rewrite <- (Znth_indep board row (@inhabitant (list Z) _) nil) by lia.
    assumption.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_7_pure : assign_addend_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_2.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_3.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_7_pure_split_goal_4.

Qed.

Lemma proof_of_assign_addend_partial_solve_wit_17_pure_split_goal_1 : assign_addend_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n partial); Intros_p Hpartial.
  dump_pre_spatial.
  repeat match goal with |- context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) by lia
  end.
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_17_pure_split_goal_2 : assign_addend_partial_solve_wit_17_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n partial); Intros_p Hpartial.
  dump_pre_spatial.
  repeat match goal with |- context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) by lia
  end.
  rewrite Z.quot_div_nonneg by lia.
  apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_17_pure_split_goal_3 : assign_addend_partial_solve_wit_17_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n partial); Intros_p Hpartial.
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  assert (Hrow : forall r, 0 <= r < 3 ->
    IntArray2.full letters 3 26 board |-- “ Zlength (Znth r board nil) = 26 ”).
  { intros r Hr.
    sep_apply (IntArray2.full_split_to_missing_i letters r 3 26 board Hr).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr letters 26 r) 26 (Znth r board nil)).
    Intros_p Hlen. dump_pre_spatial. exact Hlen. }
  prop_apply_p (Hrow 0 ltac:(lia)); Intros_p Hrow0.
  prop_apply_p (Hrow 1 ltac:(lia)); Intros_p Hrow1.
  prop_apply_p (Hrow 2 ltac:(lia)); Intros_p Hrow2.
  dump_pre_spatial.
  repeat match type of PreH17 with context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) in PreH17 by lia
  end.
  repeat match type of PreH18 with context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) in PreH18 by lia
  end.
  repeat match goal with |- context [Znth ?i partial 0] =>
    rewrite (Znth_indep partial i 0 (-1)) by lia
  end.
  rewrite ?(Znth_indep board 0 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 1 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 2 (@inhabitant (list Z) _) nil) in * by lia.
  match goal with |- AlphameticProgress _ _ _ _ (Z.quot ?s _) _ =>
    pose proof (Z.quot_rem s n ltac:(lia)) as Hdivision;
    eapply (alphametic_advance__carry_transition n column board partial partial carry
      (Z.quot s n) (Z.rem s n))
  end.
  - lia.
  - intros r Hr. assert (Hcases : r = 0 \/ r = 1 \/ r = 2) by lia.
    destruct Hcases as [-> | [-> | ->]]; lia.
  - replace 2 with row by lia. assumption.
  - reflexivity.
  - reflexivity.
  - exact PreH17.
  - lia.
  - unfold alphametic_digit, alphametic_letter. lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_17_pure : assign_addend_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_17_pure_split_goal_1.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_17_pure_split_goal_2.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_17_pure_split_goal_3.

Qed.

Lemma proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_1 : assign_addend_partial_solve_wit_21_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Z.rem sum n) with digit by lia.
  apply forall_replace__carry_transition; [assumption | first [lia | apply Z.ge_le_iff; lia]].
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_2 : assign_addend_partial_solve_wit_21_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Z.rem sum n) with digit by lia.
  apply forall_replace__carry_transition; [assumption | first [lia | apply Z.ge_le_iff; lia]].
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_3 : assign_addend_partial_solve_wit_21_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n (replace_Znth letter digit partial)); Intros_p Hpartial.
  prop_apply_p (IntArray.full_Zlength used n (replace_Znth digit 1 flags)); Intros_p Hflags.
  rewrite !replace_length__carry_transition in Hpartial, Hflags.
  dump_pre_spatial.
  replace (Z.rem sum n) with digit by lia.
  eapply write_used__carry_transition; try eassumption; lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_4 : assign_addend_partial_solve_wit_21_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n (replace_Znth letter digit partial)); Intros_p Hpartial.
  prop_apply_p (IntArray.full_Zlength used n (replace_Znth digit 1 flags)); Intros_p Hflags.
  rewrite !replace_length__carry_transition in Hpartial, Hflags.
  prop_apply_p (IntArray2.full_Zlength letters 3 26 board); Intros_p Hboard.
  assert (Hrow : forall r, 0 <= r < 3 ->
    IntArray2.full letters 3 26 board |-- “ Zlength (Znth r board nil) = 26 ”).
  { intros r Hr.
    sep_apply (IntArray2.full_split_to_missing_i letters r 3 26 board Hr).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr letters 26 r) 26 (Znth r board nil)).
    Intros_p Hlen. dump_pre_spatial. exact Hlen. }
  prop_apply_p (Hrow 0 ltac:(lia)); Intros_p Hrow0.
  prop_apply_p (Hrow 1 ltac:(lia)); Intros_p Hrow1.
  prop_apply_p (Hrow 2 ltac:(lia)); Intros_p Hrow2.
  dump_pre_spatial.
  replace (Z.rem sum n) with digit by lia.
  rewrite ?(Znth_indep board 0 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 1 (@inhabitant (list Z) _) nil),
    ?(Znth_indep board 2 (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hprogress : AlphameticProgress n board column 2 carry partial)
    by (replace 2 with row by lia; assumption).
  destruct Hprogress as [Hsuffix [Hadd Heqn]].
  assert (Hrange : forall r k, 0 <= r < 3 -> 0 <= k < n ->
    0 <= alphametic_letter board r k < n).
  { intros r k Hr Hk. unfold alphametic_letter.
    multimatch goal with H : forall _ _ : Z, _ |- _ => eapply H; repeat split; lia end. }
  eapply (alphametic_advance__carry_transition n column board partial
    (replace_Znth letter digit partial) carry (Z.quot sum n) digit).
  - lia.
  - intros r Hr. assert (Hcases : r = 0 \/ r = 1 \/ r = 2) by lia.
    destruct Hcases as [-> | [-> | ->]]; lia.
  - repeat split; assumption.
  - intros r k Hr Hk. eapply assigned_lookup_preserved__carry_transition with (n := n);
      try eassumption; try lia. apply Hrange; lia. apply Hsuffix; lia.
  - intros r Hr. eapply assigned_lookup_preserved__carry_transition with (n := n);
      try eassumption; try lia. apply Hrange; lia. apply Hadd; lia.
  - unfold alphametic_digit, alphametic_letter. rewrite <- PreH29.
    apply Znth_replace_Znth_Same; lia.
  - lia.
  - unfold alphametic_digit, alphametic_letter.
    pose proof (Z.quot_rem sum n ltac:(lia)). lia.
Qed.

Lemma proof_of_assign_addend_partial_solve_wit_21_pure : assign_addend_partial_solve_wit_21_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_1.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_2.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_3.
  - Goal_apply proof_of_assign_addend_partial_solve_wit_21_pure_split_goal_4.





Qed.

Lemma proof_of_solve_column_return_wit_2 : solve_column_return_wit_2.
Proof.
  aggressive_pre_process; apply dump_spatial_left; assumption.
Qed.

Lemma proof_of_solve_column_return_wit_3_split_goal_1 : solve_column_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hend : column = -1) by lia.
  rewrite Hend in PreH14.
  eapply no_candidate_carry__column_exit; try eassumption.
  intros r c Hr Hc. unfold alphametic_letter. apply PreH9; lia.
Qed.

Lemma proof_of_solve_column_return_wit_3 : solve_column_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_column_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_solve_column_return_wit_4 : solve_column_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n partial).
  Intros_p Hlength.
  assert (Hend : column = -1) by lia.
  assert (Hcandidate : AlphameticCandidate n board
    partial partial).
  { eapply complete_assignment__column_exit; try eassumption.
    rewrite Hend, PreH1 in PreH14. exact PreH14. }
  Exists partial flags.
  split_pure_spatial.
  - cancel (IntArray2.full letters 3 26 board).
    cancel (IntArray.full digits n partial).
    cancel (IntArray.full used n flags).
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_solve_alphametic_entail_wit_1 : solve_alphametic_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) (@nil Z) unique.
  rewrite (IntArray.seg_empty digits 0 0).
  rewrite (IntArray.seg_empty (&("used")) 0 0).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg digits n).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("used")) 26).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | constructor | lia].
Qed.

Lemma proof_of_solve_alphametic_entail_wit_2 : solve_alphametic_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpartial : Forall (eq (-1)) (partial ++ (-1) :: nil)).
  { apply Forall_app. split; [assumption | repeat constructor]. }
  assert (Hflags : Forall (eq 0) (flags ++ 0 :: nil)).
  { apply Forall_app. split; [assumption | repeat constructor]. }
  destruct (Z_lt_ge_dec (i + 1) n) as [Hmore | Hdone].
  - Left.
    Exists (partial ++ (-1) :: nil) (flags ++ 0 :: nil) unique.
    split_pure_spatial.
    + cancel (IntArray2.full letters 3 26 board).
      cancel (IntArray.seg digits 0 (i + 1) (partial ++ (-1) :: nil)).
      cancel (IntArray.undef_seg digits (i + 1) n).
      cancel (IntArray.seg (&("used")) 0 (i + 1) (flags ++ 0 :: nil)).
      cancel (IntArray.undef_seg (&("used")) (i + 1) 26).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - assert (Heq : i + 1 = n) by lia.
    Right.
    Exists (partial ++ (-1) :: nil) (flags ++ 0 :: nil) unique.
    split_pure_spatial.
    + rewrite Heq.
      rewrite (IntArray.undef_seg_empty digits n).
      sep_apply_l_atomic (IntArray.seg_to_full digits 0 n (partial ++ (-1) :: nil)).
      sep_apply_l_atomic (IntArray.seg_to_full (&("used")) 0 n (flags ++ 0 :: nil)).
      rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r.
      cancel (IntArray2.full letters 3 26 board).
      cancel (IntArray.full digits n (partial ++ (-1) :: nil)).
      cancel (IntArray.full (&("used")) n (flags ++ 0 :: nil)).
      cancel (IntArray.undef_seg (&("used")) n 26).
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solve_alphametic_entail_wit_3_1_split_goal_1 : solve_alphametic_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  split; [reflexivity | exact (proj1 PreH2)].
Qed.

Lemma proof_of_solve_alphametic_entail_wit_3_1_split_goal_spatial : solve_alphametic_entail_wit_3_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace ((&("used")) + 0 * sizeof(INT)) with (&("used")) by lia.
  sep_apply (IntArray.full_to_undef_full (&("used")) n final_flags).
  sep_apply (IntArray.undef_full_to_undef_seg (&("used")) n).
  sep_apply (IntArray.undef_seg_merge_to_undef_full (&("used")) 0 n 26 ltac:(lia)).
  replace ((&("used")) + 0 * sizeof(INT)) with (&("used")) by lia.
  replace (26 - 0) with 26 by lia.
  cancel (IntArray.undef_full (&("used")) 26).
Qed.

Lemma proof_of_solve_alphametic_entail_wit_3_1 : solve_alphametic_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_alphametic_entail_wit_3_1_split_goal_spatial.
  - Goal_apply proof_of_solve_alphametic_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_solve_alphametic_entail_wit_3_2_split_goal_1 : solve_alphametic_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  exfalso.
  apply (PreH2 unique).
  split; [exact PreH10 |].
  unfold AlphameticExtends.
  intros x _ Hassigned.
  assert (Hunassigned : forall values, Forall (eq (-1)) values ->
    forall k, nth k values (-1) = -1).
  { intros values Hall. induction Hall as [| a xs Ha Hall IH]; intros [| k]; simpl.
    - reflexivity.
    - reflexivity.
    - symmetry; exact Ha.
    - apply IH. }
  unfold Znth in Hassigned.
  rewrite (Hunassigned partial PreH12) in Hassigned. lia.
Qed.

Lemma proof_of_solve_alphametic_entail_wit_3_2_split_goal_spatial : solve_alphametic_entail_wit_3_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace ((&("used")) + 0 * sizeof(INT)) with (&("used")) by lia.
  sep_apply (IntArray.full_to_undef_full (&("used")) n flags).
  sep_apply (IntArray.undef_full_to_undef_seg (&("used")) n).
  sep_apply (IntArray.undef_seg_merge_to_undef_full (&("used")) 0 n 26 ltac:(lia)).
  replace ((&("used")) + 0 * sizeof(INT)) with (&("used")) by lia.
  replace (26 - 0) with 26 by lia.
  cancel (IntArray.undef_full (&("used")) 26).
Qed.

Lemma proof_of_solve_alphametic_entail_wit_3_2 : solve_alphametic_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_alphametic_entail_wit_3_2_split_goal_spatial.
  - Goal_apply proof_of_solve_alphametic_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_1 : solve_alphametic_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply Forall_impl with (P := eq (-1)); [intros x Hx; lia | assumption].
Qed.

Lemma proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_2 : solve_alphametic_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply Forall_impl with (P := eq (-1));
    [intros x Hx; first [lia | apply Z.ge_le_iff; lia] | assumption].
Qed.

Lemma proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_3 : solve_alphametic_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hlookup : forall (v : Z) xs,
    Forall (eq v) xs -> forall k, Znth k xs v = v).
  { intros v xs H k. unfold Znth.
    generalize (Z.to_nat k) as t.
    induction H; intros [|t]; simpl; auto. }
  unfold AlphameticUsed.
  split.
  - intros x y Hx Hy Hsign Heq.
    rewrite (Hlookup (-1) partial) in Hsign by assumption. lia.
  - intros digit Hrange. left. split.
    + apply Hlookup. assumption.
    + intros x Hx. rewrite (Hlookup (-1) partial) by assumption. lia.
Qed.

Lemma proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_4 : solve_alphametic_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold AlphameticProgress.
  split; [intros; lia | split; [intros; lia |]].
  replace (n - 1 + 1) with n by lia.
  assert (Hempty : forall (xs : list Z), sublist n n xs = nil).
  { intros xs. unfold sublist. apply skipn_all2.
    rewrite length_firstn. lia. }
  unfold alphametic_value. rewrite !Hempty. reflexivity.
Qed.

Lemma proof_of_solve_alphametic_partial_solve_wit_3_pure : solve_alphametic_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_solve_alphametic_partial_solve_wit_3_pure_split_goal_4.

Qed.

Lemma proof_of_solve_column_implementation_entail_column_contract : solve_column_implementation_entail_column_contract.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists board partial flags.
  apply sepcon_cancel_end.
  - split_pure_spatial.
    + cancel (IntArray2.full letters 3 26 board).
      cancel (IntArray.full digits n partial).
      cancel (IntArray.full used n flags).
    + split_pures; dump_pre_spatial; assumption.
  - Intros_r retval.
    apply_sepcon_adjoint.
    elim_emp.
    unfold derivable1.
    intros memory Hpost.
    exact Hpost.
Qed.
