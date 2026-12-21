From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_goal.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib.
Local Open Scope sac.

Lemma proof_of_P1004_safety_wit_56_split_goal_1 : P1004_safety_wit_56_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH21 (first-1) (first_col-1) ltac:(lia)) as Hfirst.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred1.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred2.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred3.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred4.
  int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_56_split_goal_2 : P1004_safety_wit_56_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH21 (first-1) (first_col-1) ltac:(lia)) as Hfirst.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred1.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred2.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred3.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22) as Hpred4.
  int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_56 : P1004_safety_wit_56.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_56_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_56_split_goal_2.
Qed.

Lemma proof_of_P1004_safety_wit_61_split_goal_1 : P1004_safety_wit_61_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH22 (first-1) (first_col-1) ltac:(lia)) as Hfirst.
  pose proof (PreH22 (second-1) (second_col-1) ltac:(lia)) as Hsecond.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred1.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred2.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred3.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred4.
  int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_61_split_goal_2 : P1004_safety_wit_61_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH22 (first-1) (first_col-1) ltac:(lia)) as Hfirst.
  pose proof (PreH22 (second-1) (second_col-1) ltac:(lia)) as Hsecond.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred1.
  pose proof (grid_predecessor_interval__overflow n _ table step first second (first-1) second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred2.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred3.
  pose proof (grid_predecessor_interval__overflow n _ table step first second first second
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH23) as Hpred4.
  int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_61 : P1004_safety_wit_61.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_61_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_61_split_goal_2.
Qed.

Lemma proof_of_P1004_entail_wit_1_split_goal_1 : P1004_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress; intros rank a b Hrank Ha Hca Hb Hcb Hcursor; lia.
Qed.

Lemma proof_of_P1004_entail_wit_1 : P1004_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_2_1_split_goal_1 : P1004_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH9 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH9 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_2_1 : P1004_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_2_1_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_2_2_split_goal_1 : P1004_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH9 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH9 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_2_2 : P1004_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_2_2_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_3_1_split_goal_1 : P1004_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH13 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH13 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_3_1 : P1004_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_3_1_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_3_2_split_goal_1 : P1004_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH13 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH13 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_3_2 : P1004_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_3_2_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_4_1 : P1004_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hplane : 0 <= step - 1 < 2 * n + 1) by lia.
  assert (Hrow : 0 <= first - 1 < 10) by lia.
  assert (Hfirst : 0 < first - 1 < step - 1) by lia.
  assert (Hsecond : 0 < second - 1 < step - 1) by lia.
  prop_apply (IntArray3.full_Zlength dp (2 * n + 1) 10 10 table).
  Intros_p Hplanes.
  assert (Hrow_width :
    IntArray3.full dp (2 * n + 1) 10 10 table |--
    “ Zlength (Znth (step - 1) table nil) = 10 ”).
  { sep_apply (IntArray3.full_split_to_missing_i dp (step - 1)
      (2 * n + 1) 10 10 table Hplane).
    prop_apply (IntArray2.full_Zlength (IntArray3.plane_addr dp 10 10 (step - 1))
      10 10 (Znth (step - 1) table nil)).
    Intros_p Hlength.
    dump_pre_spatial. exact Hlength. }
  prop_apply Hrow_width.
  Intros_p Hrows.
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; lia);
      try (first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]; lia).
    unfold GridPreviousValue.
    rewrite (proj2 (Z.ltb_lt 0 (first - 1)) (proj1 Hfirst)),
      (proj2 (Z.ltb_lt (first - 1) (step - 1)) (proj2 Hfirst)),
      (proj2 (Z.ltb_lt 0 (second - 1)) (proj1 Hsecond)),
      (proj2 (Z.ltb_lt (second - 1) (step - 1)) (proj2 Hsecond)).
    cbn [andb].
    rewrite (Znth_indep table (step - 1) inhabitant nil) by lia.
    rewrite (Znth_indep (Znth (step - 1) table nil) (first - 1) inhabitant nil) by lia.
    reflexivity.
Qed.

Lemma proof_of_P1004_entail_wit_4_2 : P1004_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hplane : 0 <= step - 1 < 2 * n + 1) by lia.
  assert (Hrow : 0 <= first - 1 < 10) by lia.
  assert (Hfirst : 0 < first - 1 < step - 1) by lia.
  assert (Hsecond : 0 < second - 1 < step - 1) by lia.
  prop_apply (IntArray3.full_Zlength dp (2 * n + 1) 10 10 table).
  Intros_p Hplanes.
  assert (Hrow_width :
    IntArray3.full dp (2 * n + 1) 10 10 table |--
    “ Zlength (Znth (step - 1) table nil) = 10 ”).
  { sep_apply (IntArray3.full_split_to_missing_i dp (step - 1)
      (2 * n + 1) 10 10 table Hplane).
    prop_apply (IntArray2.full_Zlength (IntArray3.plane_addr dp 10 10 (step - 1))
      10 10 (Znth (step - 1) table nil)).
    Intros_p Hlength.
    dump_pre_spatial. exact Hlength. }
  prop_apply Hrow_width.
  Intros_p Hrows.
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; lia);
      try (first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]; lia).
    unfold GridPreviousValue.
    rewrite (proj2 (Z.ltb_lt 0 (first - 1)) (proj1 Hfirst)),
      (proj2 (Z.ltb_lt (first - 1) (step - 1)) (proj2 Hfirst)),
      (proj2 (Z.ltb_lt 0 (second - 1)) (proj1 Hsecond)),
      (proj2 (Z.ltb_lt (second - 1) (step - 1)) (proj2 Hsecond)).
    cbn [andb].
    rewrite (Znth_indep table (step - 1) inhabitant nil) by lia.
    rewrite (Znth_indep (Znth (step - 1) table nil) (first - 1) inhabitant nil) by lia.
    reflexivity.
Qed.

Lemma proof_of_P1004_entail_wit_4_3_split_goal_1 : P1004_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (unfold GridPreviousValue;
  rewrite (proj2 (Z.ltb_ge 0 (first - 1))) by lia;
  reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_3_split_goal_2 : P1004_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_3_split_goal_3 : P1004_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_3 : P1004_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_4_3_split_goal_3.

Qed.

Lemma proof_of_P1004_entail_wit_4_4_split_goal_1 : P1004_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (unfold GridPreviousValue;
  rewrite (proj2 (Z.ltb_ge 0 (first - 1))) by lia;
  reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_4_split_goal_2 : P1004_entail_wit_4_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_4_split_goal_3 : P1004_entail_wit_4_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_4 : P1004_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_4_4_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_4_4_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_4_4_split_goal_3.

Qed.

Lemma proof_of_P1004_entail_wit_4_5_split_goal_1 : P1004_entail_wit_4_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (unfold GridPreviousValue;
  rewrite (proj2 (Z.ltb_ge 0 (second - 1))) by lia;
  repeat (rewrite andb_false_l || rewrite andb_false_r); reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_5_split_goal_2 : P1004_entail_wit_4_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_5_split_goal_3 : P1004_entail_wit_4_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_5 : P1004_entail_wit_4_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_4_5_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_4_5_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_4_5_split_goal_3.

Qed.

Lemma proof_of_P1004_entail_wit_4_6_split_goal_1 : P1004_entail_wit_4_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (unfold GridPreviousValue;
  rewrite (proj2 (Z.ltb_ge 0 (second - 1))) by lia;
  repeat (rewrite andb_false_l || rewrite andb_false_r); reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_6_split_goal_2 : P1004_entail_wit_4_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_6_split_goal_3 : P1004_entail_wit_4_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    (first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]; reflexivity).
Qed.

Lemma proof_of_P1004_entail_wit_4_6 : P1004_entail_wit_4_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_4_6_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_4_6_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_4_6_split_goal_3.

Qed.

Lemma proof_of_P1004_entail_wit_5_1 : P1004_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.full_Zlength dp (2*n+1) 10 10 table).
  Intros_p Htable.
  add_pure (Zlength (Znth (step-1) table nil) = 10) as Hplane.
  { sep_apply (IntArray3.full_split_to_missing_i dp (step-1) (2*n+1) 10 10 table ltac:(lia)).
    prop_apply_p (IntArray2.full_Zlength (IntArray3.plane_addr dp 10 10 (step-1)) 10 10 (Znth (step-1) table nil)).
    Intros_p Hplane_length. dump_pre_spatial. exact Hplane_length. }
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hread : Znth second (Znth (first-1) (Znth (step-1) table inhabitant) inhabitant) 0 =
      GridPreviousValue table (step-1) (first-1) second).
    { unfold GridPreviousValue. repeat match goal with |- context [ (?x <? ?y)%Z ] =>
    rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) end;
  cbn [andb].
      rewrite (Znth_indep table (step-1) inhabitant nil) by lia.
      rewrite (Znth_indep (Znth (step-1) table nil) (first-1) inhabitant nil) by lia.
      reflexivity. }
    rewrite <- PreH26. rewrite <- Hread. rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma proof_of_P1004_entail_wit_5_2_split_goal_1 : P1004_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply Z.max_l.
  assert (Hbest : 0 <= best).
  { rewrite PreH26. eapply previous_nonnegative__candidate_second; [exact PreH25 | lia ..]. }
  unfold GridPreviousValue. repeat match goal with |- context [ (?x <? ?y)%Z ] =>
    rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) end;
  cbn [andb].
  destruct (Z_lt_ge_dec (step-1) (Zlength table)) as [Hin | Hout].
  - rewrite (Znth_indep table (step-1) inhabitant nil) in PreH1 by lia.
    destruct (Z_lt_ge_dec (first-1) (Zlength (Znth (step-1) table nil))) as [Hrow | Hout].
    + rewrite (Znth_indep _ (first-1) inhabitant nil) in PreH1 by lia. exact PreH1.
    + assert (Hempty : Znth (first-1) (Znth (step-1) table nil) nil = nil).
      { unfold Znth. apply nth_overflow. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite Zlength_correct in Hout. unfold Znth in Hout. lia. }
      rewrite Hempty. unfold Znth. destruct (Z.to_nat second); exact Hbest.
  - assert (Hempty : Znth (step-1) table nil = nil).
    { unfold Znth. apply nth_overflow. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite Zlength_correct in Hout. unfold Znth in Hout. lia. }
    rewrite Hempty. unfold Znth. destruct (Z.to_nat (first-1)), (Z.to_nat second); exact Hbest.
Qed.

Lemma proof_of_P1004_entail_wit_5_2 : P1004_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_5_2_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_5_3_split_goal_1 : P1004_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply Z.max_l.
  rewrite (previous_skipped__candidate_second table (step-1) (first-1) second ltac:(first [left; lia | right; lia])).
  match goal with
  | [ Heq : best = GridPreviousValue _ _ _ _, Hprogress : GridDiagonalProgress _ _ _ _ _ _ |- _ ] =>
      rewrite Heq; eapply previous_nonnegative__candidate_second; [exact Hprogress | lia ..]
  end.
Qed.

Lemma proof_of_P1004_entail_wit_5_3 : P1004_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_5_3_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_5_4_split_goal_1 : P1004_entail_wit_5_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply Z.max_l.
  rewrite (previous_skipped__candidate_second table (step-1) (first-1) second ltac:(first [left; lia | right; lia])).
  match goal with
  | [ Heq : best = GridPreviousValue _ _ _ _, Hprogress : GridDiagonalProgress _ _ _ _ _ _ |- _ ] =>
      rewrite Heq; eapply previous_nonnegative__candidate_second; [exact Hprogress | lia ..]
  end.
Qed.

Lemma proof_of_P1004_entail_wit_5_4 : P1004_entail_wit_5_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_5_4_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_6_1 : P1004_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrank : 0 <= step - 1 < 2*n+1) by lia.
  prop_apply_p (IntArray3.full_Zlength dp (2*n+1) 10 10 table).
  Intros_p Hlength.
  sep_apply (IntArray3.full_split_to_missing_i dp (step-1) (2*n+1) 10 10 table Hrank).
  prop_apply_p (IntArray3.PlaneArray.full_Zlength (IntArray3.plane_addr dp 10 10 (step-1))
    10 10 (Znth (step-1) table nil)).
  Intros_p Hrows.
  sep_apply (IntArray3.missing_i_merge_to_full dp (step-1) (2*n+1) 10 10
    table (Znth (step-1) table nil) Hrank).
  rewrite replace_Znth_Znth.
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hbest : best = Z.max _ _,
      Hobs : Znth (second-1) (Znth first (Znth (step-1) table ?dplane) ?drow) 0 > best |- _ =>
        rewrite <- Hbest;
        rewrite (Znth_indep table (step-1) dplane nil) in Hobs |- * by lia;
        rewrite (Znth_indep (Znth (step-1) table nil) first drow nil) in Hobs |- * by lia;
        rewrite grid_previous_read__candidate_third by lia;
        symmetry; apply Z.max_r; lia
    end.
Qed.

Lemma proof_of_P1004_entail_wit_6_2_split_goal_1 : P1004_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnonneg : 0 <= best).
  { match goal with
    | Hbest : best = Z.max ?a ?b, Hprog : GridDiagonalProgress _ _ _ _ _ _ |- _ =>
      pose proof (grid_first_previous_nonnegative__candidate_third _ _ _ _ _ _ Hprog
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      pose proof (Z.le_max_l a b); lia
    end. }
  symmetry. apply Z.max_l.
  eapply grid_third_observed_le__candidate_third; try lia.
  eassumption.
Qed.

Lemma proof_of_P1004_entail_wit_6_2 : P1004_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_6_2_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_6_3_split_goal_1 : P1004_entail_wit_6_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnonneg : 0 <= best).
  { match goal with
    | Hbest : best = Z.max ?a ?b, Hprog : GridDiagonalProgress _ _ _ _ _ _ |- _ =>
      pose proof (grid_first_previous_nonnegative__candidate_third _ _ _ _ _ _ Hprog
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      pose proof (Z.le_max_l a b); lia
    end. }
  symmetry. apply Z.max_l.
  unfold GridPreviousValue.
  rewrite (proj2 (Z.ltb_ge first (step-1))) by lia.
  destruct (Z.ltb 0 first), (Z.ltb first (step-1)); cbn [andb]; exact Hnonneg.
Qed.

Lemma proof_of_P1004_entail_wit_6_3 : P1004_entail_wit_6_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_6_3_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_6_4_split_goal_1 : P1004_entail_wit_6_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnonneg : 0 <= best).
  { match goal with
    | Hbest : best = Z.max ?a ?b, Hprog : GridDiagonalProgress _ _ _ _ _ _ |- _ =>
      pose proof (grid_first_previous_nonnegative__candidate_third _ _ _ _ _ _ Hprog
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      pose proof (Z.le_max_l a b); lia
    end. }
  symmetry. apply Z.max_l.
  unfold GridPreviousValue.
  rewrite (proj2 (Z.ltb_ge 0 (second-1))) by lia.
  destruct (Z.ltb 0 first), (Z.ltb first (step-1)); cbn [andb]; exact Hnonneg.
Qed.

Lemma proof_of_P1004_entail_wit_6_4 : P1004_entail_wit_6_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_6_4_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_7_1 : P1004_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.full_Zlength dp (2*n+1) 10 10 table).
  Intros_p Htable.
  add_pure (Zlength (Znth (step-1) table []) = 10) as Hplane.
  { sep_apply_l_atomic (IntArray3.full_split_to_missing_i dp (step-1)
      (2*n+1) 10 10 table ltac:(lia)).
    prop_apply_p (IntArray3.PlaneArray.full_Zlength
      (IntArray3.plane_addr dp 10 10 (step-1)) 10 10 (Znth (step-1) table [])).
    Intros_p Hlength.
    dump_pre_spatial. exact Hlength. }
  assert (Eplane : Znth (step-1) table inhabitant = Znth (step-1) table [])
    by (apply Znth_indep; lia).
  assert (Erow : Znth first (Znth (step-1) table []) inhabitant =
                 Znth first (Znth (step-1) table []) [])
    by (apply Znth_indep; lia).
  Exists table.
  split_pure_spatial.
  - cancel (IntArray2.full grid n 9 rows).
    cancel (IntArray3.full dp (2*n+1) 10 10 table).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Eplane, Erow in *.
      match goal with E : best = Z.max (Z.max _ _) _ |- _ => rewrite <- E end.
      unfold GridPreviousValue at 1.
      rewrite (proj2 (Z.ltb_lt 0 first) ltac:(lia)),
              (proj2 (Z.ltb_lt first (step-1)) ltac:(lia)),
              (proj2 (Z.ltb_lt 0 second) ltac:(lia)),
              (proj2 (Z.ltb_lt second (step-1)) ltac:(lia)).
      cbn. symmetry. apply Z.max_r. lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_2_split_goal_1 : P1004_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hbest : 0 <= best).
  { match goal with
    | H : GridDiagonalProgress n ?g table step first second |- _ =>
      pose proof (fourth_nonnegative__candidate_fourth n g table step first second
        (first-1) (second-1) H ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    end;
    match goal with E : best = Z.max (Z.max _ _) _ |- _ => rewrite E end;
    lia. }
  symmetry. apply Z.max_l.
  unfold GridPreviousValue.
  rewrite (proj2 (Z.ltb_lt 0 first) ltac:(lia)),
          (proj2 (Z.ltb_lt first (step-1)) ltac:(lia)),
          (proj2 (Z.ltb_lt 0 second) ltac:(lia)),
          (proj2 (Z.ltb_lt second (step-1)) ltac:(lia)).
  cbn.
  eapply fourth_default_bound__candidate_fourth; try lia; eassumption.
Qed.

Lemma proof_of_P1004_entail_wit_7_2 : P1004_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_7_2_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_7_3_split_goal_1 : P1004_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hbest : 0 <= best).
  { match goal with
    | H : GridDiagonalProgress n ?g table step first second |- _ =>
      pose proof (fourth_nonnegative__candidate_fourth n g table step first second
        (first-1) (second-1) H ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    end;
    match goal with E : best = Z.max (Z.max _ _) _ |- _ => rewrite E end;
    lia. }
  symmetry. apply Z.max_l.
  unfold GridPreviousValue.
  rewrite (proj2 (Z.ltb_ge first (step-1)) ltac:(lia)).
  destruct (Z.ltb 0 first); cbn;  lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_3 : P1004_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_7_3_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_7_4_split_goal_1 : P1004_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hbest : 0 <= best).
  { match goal with
    | H : GridDiagonalProgress n ?g table step first second |- _ =>
      pose proof (fourth_nonnegative__candidate_fourth n g table step first second
        (first-1) (second-1) H ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    end;
    match goal with E : best = Z.max (Z.max _ _) _ |- _ => rewrite E end;
    lia. }
  symmetry. apply Z.max_l.
  unfold GridPreviousValue.
  rewrite (proj2 (Z.ltb_ge second (step-1)) ltac:(lia)).
  destruct (Z.ltb 0 first), (Z.ltb first (step-1)), (Z.ltb 0 second); cbn; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_4 : P1004_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_7_4_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_8_1 : P1004_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst first_col second_col.
  set (oldplane := Znth step table (inhabitant : list (list Z))).
  set (oldrow := Znth first oldplane (inhabitant : list Z)).
  set (score1 := Znth (step-first-1) (Znth (first-1) rows (inhabitant : list Z)) 0).
  set (score2 := Znth (step-second-1) (Znth (second-1) rows (inhabitant : list Z)) 0).
  set (newrow := replace_Znth second (best+score1+score2) oldrow).
  set (newplane := replace_Znth first newrow oldplane).
  set (addr := dp + step * (10 * (10 * sizeof(INT)))).
  prop_apply_p (IntArray3.missing_i_Zlength dp step 0 (2*n+1) 10 10 table).
  Intros_p Htab.
  prop_apply_p (IntArray2.full_Zlength grid n 9 rows).
  Intros_p Hgrid.
  prop_apply_p (IntArray2.full_Zlength addr 10 10 newplane).
  Intros_p HlenPlane.
  assert (HoldPlane : Zlength oldplane = 10)
    by (unfold newplane in HlenPlane; rewrite Zlength_replace_Znth in HlenPlane; exact HlenPlane).
  assert (HnativeRow : IntArray2.full addr 10 10 newplane |--
                       “ Zlength (Znth first newplane []) = 10 ”).
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i addr first 10 10 newplane ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr addr 10 first) 10 (Znth first newplane [])).
    Intros_p Hlen.
    dump_pre_spatial. exact Hlen. }
  prop_apply_p HnativeRow.
  Intros_p HlenRow.
  assert (HoldRow : Zlength oldrow = 10).
  { unfold newplane in HlenRow. rewrite Znth_replace_Znth_Same in HlenRow by lia.
    unfold newrow in HlenRow. now rewrite Zlength_replace_Znth in HlenRow. }
  assert (Eplane : oldplane = Znth step table []).
  { unfold oldplane. apply Znth_indep. lia. }
  assert (Erow : oldrow = Znth first (Znth step table []) []).
  { unfold oldrow. rewrite <- Eplane. apply Znth_indep. lia. }
  assert (Escore1 : Znth ((first-1)*n+(step-first)-1) (GridEntries n rows) 0 = score1).
  { unfold score1. replace ((first-1)*n+(step-first)-1)
      with ((first-1)*n+(step-first-1)) by ring.
    rewrite grid_entries_at by lia.
    now rewrite (Znth_indep rows (first-1) [] (inhabitant : list Z)) by lia. }
  assert (Escore2 : Znth ((second-1)*n+(step-second)-1) (GridEntries n rows) 0 = score2).
  { unfold score2. replace ((second-1)*n+(step-second)-1)
      with ((second-1)*n+(step-second-1)) by ring.
    rewrite grid_entries_at by lia.
    now rewrite (Znth_indep rows (second-1) [] (inhabitant : list Z)) by lia. }
  assert (Hprogress : GridDiagonalProgress n (GridEntries n rows)
                        (replace_Znth step newplane table) step first (second+1)).
  { pose proof (grid_diagonal_write__cell_transition n (GridEntries n rows)
      table step first second best) as Hwrite.
    rewrite Escore1, Escore2 in Hwrite.
    rewrite <- Erow, <- Eplane in Hwrite.
    destruct (Z.eq_dec first second) as [Heq|Hneq]; [congruence|].
    unfold newplane, newrow.
    apply Hwrite; try assumption; try lia;
      match goal with
      | |- 0 <= score1 <= 30 => unfold score1; apply PreH22; repeat split; lia
      | |- 0 <= score2 <= 30 => unfold score2; apply PreH22; repeat split; lia
      end. }
  assert (Haddr : addr = dp + step * 10 * 10 * sizeof(INT)) by (unfold addr; ring).
  rewrite Haddr.
  pose proof (IntArray3.missing_i_merge_to_full dp step (2*n+1) 10 10
    table newplane ltac:(lia)) as Hmerge.
  change (IntArray3.PlaneArray.full (IntArray3.plane_addr dp 10 10 step) 10 10 newplane)
    with (IntArray2.full (dp + step * 10 * 10 * sizeof(INT)) 10 10 newplane) in Hmerge.
  sep_apply_l_atomic Hmerge.
  destruct (Z_le_gt_dec step n) as [Hlo|Hhi].
  - match goal with H : lo = Z.max 1 (step-n) |- _ =>
      rewrite Z.max_l in H by lia end.
    match goal with H : hi = Z.min n (step-1) |- _ =>
      rewrite Z.min_r in H by lia end.
    Right. Exists (replace_Znth step newplane table).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try assumption; lia].
  - match goal with H : lo = Z.max 1 (step-n) |- _ =>
      rewrite Z.max_r in H by lia end.
    match goal with H : hi = Z.min n (step-1) |- _ =>
      rewrite Z.min_l in H by lia end.
    Left. Exists (replace_Znth step newplane table).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try assumption; lia].
Qed.

Lemma proof_of_P1004_entail_wit_8_2 : P1004_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst first_col second_col.
  set (oldplane := Znth step table (inhabitant : list (list Z))).
  set (oldrow := Znth first oldplane (inhabitant : list Z)).
  set (score1 := Znth (step-first-1) (Znth (first-1) rows (inhabitant : list Z)) 0).
  set (score2 := Znth (step-second-1) (Znth (second-1) rows (inhabitant : list Z)) 0).
  set (newrow := replace_Znth second (best+score1) oldrow).
  set (newplane := replace_Znth first newrow oldplane).
  set (addr := dp + step * (10 * (10 * sizeof(INT)))).
  prop_apply_p (IntArray3.missing_i_Zlength dp step 0 (2*n+1) 10 10 table).
  Intros_p Htab.
  prop_apply_p (IntArray2.full_Zlength grid n 9 rows).
  Intros_p Hgrid.
  prop_apply_p (IntArray2.full_Zlength addr 10 10 newplane).
  Intros_p HlenPlane.
  assert (HoldPlane : Zlength oldplane = 10)
    by (unfold newplane in HlenPlane; rewrite Zlength_replace_Znth in HlenPlane; exact HlenPlane).
  assert (HnativeRow : IntArray2.full addr 10 10 newplane |--
                       “ Zlength (Znth first newplane []) = 10 ”).
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i addr first 10 10 newplane ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr addr 10 first) 10 (Znth first newplane [])).
    Intros_p Hlen.
    dump_pre_spatial. exact Hlen. }
  prop_apply_p HnativeRow.
  Intros_p HlenRow.
  assert (HoldRow : Zlength oldrow = 10).
  { unfold newplane in HlenRow. rewrite Znth_replace_Znth_Same in HlenRow by lia.
    unfold newrow in HlenRow. now rewrite Zlength_replace_Znth in HlenRow. }
  assert (Eplane : oldplane = Znth step table []).
  { unfold oldplane. apply Znth_indep. lia. }
  assert (Erow : oldrow = Znth first (Znth step table []) []).
  { unfold oldrow. rewrite <- Eplane. apply Znth_indep. lia. }
  assert (Escore1 : Znth ((first-1)*n+(step-first)-1) (GridEntries n rows) 0 = score1).
  { unfold score1. replace ((first-1)*n+(step-first)-1)
      with ((first-1)*n+(step-first-1)) by ring.
    rewrite grid_entries_at by lia.
    now rewrite (Znth_indep rows (first-1) [] (inhabitant : list Z)) by lia. }
  assert (Escore2 : Znth ((second-1)*n+(step-second)-1) (GridEntries n rows) 0 = score2).
  { unfold score2. replace ((second-1)*n+(step-second)-1)
      with ((second-1)*n+(step-second-1)) by ring.
    rewrite grid_entries_at by lia.
    now rewrite (Znth_indep rows (second-1) [] (inhabitant : list Z)) by lia. }
  assert (Hprogress : GridDiagonalProgress n (GridEntries n rows)
                        (replace_Znth step newplane table) step first (second+1)).
  { pose proof (grid_diagonal_write__cell_transition n (GridEntries n rows)
      table step first second best) as Hwrite.
    rewrite Escore1, Escore2 in Hwrite.
    rewrite <- Erow, <- Eplane in Hwrite.
    destruct (Z.eq_dec first second) as [Heq|Hneq]; [|congruence].
    rewrite Z.add_0_r in Hwrite.
    unfold newplane, newrow.
    apply Hwrite; try assumption; try lia;
      match goal with
      | |- 0 <= score1 <= 30 => unfold score1; apply PreH22; repeat split; lia
      | |- 0 <= score2 <= 30 => unfold score2; apply PreH22; repeat split; lia
      end. }
  assert (Haddr : addr = dp + step * 10 * 10 * sizeof(INT)) by (unfold addr; ring).
  rewrite Haddr.
  pose proof (IntArray3.missing_i_merge_to_full dp step (2*n+1) 10 10
    table newplane ltac:(lia)) as Hmerge.
  change (IntArray3.PlaneArray.full (IntArray3.plane_addr dp 10 10 step) 10 10 newplane)
    with (IntArray2.full (dp + step * 10 * 10 * sizeof(INT)) 10 10 newplane) in Hmerge.
  sep_apply_l_atomic Hmerge.
  destruct (Z_le_gt_dec step n) as [Hlo|Hhi].
  - match goal with H : lo = Z.max 1 (step-n) |- _ =>
      rewrite Z.max_l in H by lia end.
    match goal with H : hi = Z.min n (step-1) |- _ =>
      rewrite Z.min_r in H by lia end.
    Right. Exists (replace_Znth step newplane table).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try assumption; lia].
  - match goal with H : lo = Z.max 1 (step-n) |- _ =>
      rewrite Z.max_r in H by lia end.
    match goal with H : hi = Z.min n (step-1) |- _ =>
      rewrite Z.min_l in H by lia end.
    Left. Exists (replace_Znth step newplane table).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try assumption; lia].
Qed.

Lemma proof_of_P1004_entail_wit_9_1_split_goal_1 : P1004_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH16 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH16 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_9_1 : P1004_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_9_1_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_9_2_split_goal_1 : P1004_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH16 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH16 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_9_2 : P1004_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_9_2_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_10_1_split_goal_1 : P1004_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH13 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH13 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_10_1 : P1004_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_10_1_split_goal_1.

Qed.

Lemma proof_of_P1004_entail_wit_10_2_split_goal_1 : P1004_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold GridDiagonalProgress in PreH13 |- *.
  all: intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  all: apply (PreH13 rank a b Hrank Ha Hca Hb Hcb).
  all: lia.
Qed.

Lemma proof_of_P1004_entail_wit_10_2 : P1004_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_10_2_split_goal_1.

Qed.

Lemma proof_of_P1004_return_wit_1 : P1004_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists table.
  split_pure_spatial.
  - repeat progress cancel.
  - prop_apply_p (IntArray3.full_Zlength dp (2*n+1) 10 10 table).
    Intros_p Htable.
    sep_apply_l_atomic (IntArray3.full_split_to_missing_i dp (2*n)
      (2*n+1) 10 10 table ltac:(lia)).
    prop_apply_p (IntArray3.PlaneArray.full_Zlength
      (IntArray3.plane_addr dp 10 10 (2*n)) 10 10
      (Znth (2*n) table nil)).
    Intros_p Hplane.
    dump_pre_spatial.
    rewrite (Znth_indep table (2*n) inhabitant nil) by lia.
    rewrite (Znth_indep (Znth (2*n) table nil) n inhabitant nil) by lia.
    pose proof (proj2 (PreH7 (2*n) n n
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; lia))) as Hopt.
    replace (2*n-n) with n in Hopt by lia.
    exact Hopt.
Qed.

