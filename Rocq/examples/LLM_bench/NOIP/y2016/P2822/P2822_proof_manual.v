From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822 Require Import P2822_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822 Require Import P2822_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib.
Local Open Scope sac.

Lemma proof_of_P2822_prepare_safety_wit_8_split_goal_1 : P2822_prepare_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full choose_mod ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength choose_mod rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_coeff_sum_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix) as Hbound
  end.
  cbn zeta in Hbound.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_8_split_goal_2 : P2822_prepare_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full choose_mod ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength choose_mod rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_coeff_sum_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix) as Hbound
  end.
  cbn zeta in Hbound.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_8 : P2822_prepare_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_35_split_goal_1 : P2822_prepare_safety_wit_35_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_35_split_goal_2 : P2822_prepare_safety_wit_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_35 : P2822_prepare_safety_wit_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_35_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_35_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_38_split_goal_1 : P2822_prepare_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_38_split_goal_2 : P2822_prepare_safety_wit_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_38 : P2822_prepare_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_38_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_38_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_41_split_goal_1 : P2822_prepare_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_41_split_goal_2 : P2822_prepare_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_41 : P2822_prepare_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_41_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_41_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_44_split_goal_1 : P2822_prepare_safety_wit_44_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_44_split_goal_2 : P2822_prepare_safety_wit_44_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_44 : P2822_prepare_safety_wit_44.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_44_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_44_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_47_split_goal_1 : P2822_prepare_safety_wit_47_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_47_split_goal_2 : P2822_prepare_safety_wit_47_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | |- context [IntArray2.mixed_full prefix ?rows ?cols ?contents] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix rows cols contents)
  end.
  Intros_p Hrows.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  dump_pre_spatial.
  match goal with Hprefix : PascalRectanglePrefix _ _ _ _ _ _ |- _ =>
    pose proof (previous_row_count_bound__coefficient_and_top_safety limit k i j coeff counts inhabitant ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprefix)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_47 : P2822_prepare_safety_wit_47.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_47_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_47_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_64_split_goal_1 : P2822_prepare_safety_wit_64_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_64_split_goal_2 : P2822_prepare_safety_wit_64_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_64 : P2822_prepare_safety_wit_64.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_64_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_64_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_67_split_goal_1 : P2822_prepare_safety_wit_67_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_67_split_goal_2 : P2822_prepare_safety_wit_67_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_67 : P2822_prepare_safety_wit_67.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_67_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_67_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_70_split_goal_1 : P2822_prepare_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_70_split_goal_2 : P2822_prepare_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_70 : P2822_prepare_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_73_split_goal_1 : P2822_prepare_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_73_split_goal_2 : P2822_prepare_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    pose proof (H (row - 1) col ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [_ [Htop HtopCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first (row - 1) col k _ ltac:(lia) ltac:(lia) HtopCount)
      as HtopBound;
    rewrite (Znth_indep matrix (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Htop);
    rewrite Array2.replace_mixed_row_roundtrip;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_73 : P2822_prepare_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_76_split_goal_1 : P2822_prepare_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_76_split_goal_2 : P2822_prepare_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [matrix] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  rewrite !replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?matrix |- _ =>
    pose proof (H row (col - 1) ltac:(lia) ltac:(lia) ltac:(right; lia))
      as [_ [_ HleftCount]];
    pose proof (binomial_rectangle_bounds__prefix_safety_first row (col - 1) k _ ltac:(lia) ltac:(lia) HleftCount)
      as HleftBound;
    rewrite (Znth_indep matrix row inhabitant nil) by lia
  end.
  nia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_76 : P2822_prepare_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_103_split_goal_1 : P2822_prepare_safety_wit_103_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_103_split_goal_2 : P2822_prepare_safety_wit_103_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_103 : P2822_prepare_safety_wit_103.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_103_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_103_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_108_split_goal_1 : P2822_prepare_safety_wit_108_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_108_split_goal_2 : P2822_prepare_safety_wit_108_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_108 : P2822_prepare_safety_wit_108.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_108_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_108_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_113_split_goal_1 : P2822_prepare_safety_wit_113_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_113_split_goal_2 : P2822_prepare_safety_wit_113_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_113 : P2822_prepare_safety_wit_113.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_113_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_113_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_118_split_goal_1 : P2822_prepare_safety_wit_118_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_118_split_goal_2 : P2822_prepare_safety_wit_118_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k i j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop Ctop]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft Cleft]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [_ Cdiag]];
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) j k _ ltac:(lia) ltac:(lia) Ctop) as Btop;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        i (j - 1) k _ ltac:(lia) ltac:(lia) Cleft) as Bleft;
      pose proof (binomial_rectangle_bounds__prefix_safety_subtract
        (i - 1) (j - 1) k _ ltac:(lia) ltac:(lia) Cdiag) as Bdiag
  end.
  match goal with
  | |- context [Znth (i - 1) counts ?d] =>
      rewrite (Znth_indep counts (i - 1) d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  match goal with
  | |- context [Znth i counts ?d] =>
      rewrite (Znth_indep counts i d nil) by lia
  end.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  destruct Btop as [[? ?] ?]; destruct Bleft as [[? ?] ?]; destruct Bdiag as [[? ?] ?].
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_118 : P2822_prepare_safety_wit_118.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_118_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_118_split_goal_2.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_1_split_goal_1 : P2822_prepare_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PascalRectanglePrefix.
  intros r c Hr Hc [Hrow | [Hrow Hcol]]; lia.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_1 : P2822_prepare_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_1 : P2822_prepare_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  pose proof (p2822_mixed_read_unchanged__matrix_updates coeff (i-1) (j-1)
    (Array2.mixed_cell_def _ _ _ (proj1 (Hprefix (i-1) (j-1)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hread1.
  rewrite Hread1 in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates coeff (i-1) (j)
    (Array2.mixed_cell_def _ _ _ (proj1 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hread2.
  rewrite Hread2 in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j)
    (proj1 (proj2 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hctop.
  rewrite Hctop in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i) (j-1)
    (proj1 (proj2 (Hprefix (i) (j-1)
       ltac:(lia) ltac:(lia) ltac:(right; lia))))) as Hcleft.
  rewrite Hcleft in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j-1)
    (proj1 (proj2 (Hprefix (i-1) (j-1)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hcdiag.
  rewrite Hcdiag in *.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  assert (Hres : Z.rem (Array2.mixed_val (Znth (i - 1) coeff nil) (j - 1) +
                   Array2.mixed_val (Znth (i - 1) coeff nil) j) k =
                   LucasBinomialCoefficient i j mod k)
      by (eapply p2822_interior_residue__matrix_updates; try exact Hprefix; lia).
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    +
      assert (Hsel : (Z.leb j i) = true) by (apply Z.leb_le; lia).
      rewrite Hsel.
      exact Hres.
    + apply (p2822_interior_count__matrix_updates limit k i j coeff counts 1); [lia | lia | exact Hprefix | ].
      destruct (prop_dec (j <= i /\ (k | LucasBinomialCoefficient i j))) as [Hhit | Hmiss].
      * reflexivity.
      * exfalso. apply Hmiss; split; [lia | ].
        apply Z.mod_divide; [lia | ].
        rewrite <- Hres. exact PreH5.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_2 : P2822_prepare_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j)
    (proj1 (proj2 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hctop.
  rewrite Hctop in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i) (j-1)
    (proj1 (proj2 (Hprefix (i) (j-1)
       ltac:(lia) ltac:(lia) ltac:(right; lia))))) as Hcleft.
  rewrite Hcleft in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j-1)
    (proj1 (proj2 (Hprefix (i-1) (j-1)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hcdiag.
  rewrite Hcdiag in *.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    +
      assert (Hsel : (Z.leb j i) = false) by (apply Z.leb_gt; lia).
      now rewrite Hsel.
    +
      apply (p2822_interior_count__matrix_updates limit k i j coeff counts 0); [lia | lia | exact Hprefix | ].
      destruct (prop_dec (j <= i /\ (k | LucasBinomialCoefficient i j))) as [Hhit | Hmiss].
      * destruct Hhit; lia.
      * reflexivity.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_3 : P2822_prepare_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j)
    (proj1 (proj2 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hctop.
  rewrite Hctop in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i) (j-1)
    (proj1 (proj2 (Hprefix (i) (j-1)
       ltac:(lia) ltac:(lia) ltac:(right; lia))))) as Hcleft.
  rewrite Hcleft in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j-1)
    (proj1 (proj2 (Hprefix (i-1) (j-1)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hcdiag.
  rewrite Hcdiag in *.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    +
      assert (Hsel : (Z.leb j i) = true) by (apply Z.leb_le; lia).
      rewrite Hsel.
      subst j.
      rewrite (proj1 (proj2 (binomial_boundary_values__prefix_boundaries i i ltac:(lia)))).
      symmetry; apply Z.mod_small; lia.
    +
      apply (p2822_interior_count__matrix_updates limit k i j coeff counts 0); [lia | lia | exact Hprefix | ].
      destruct (prop_dec (j <= i /\ (k | LucasBinomialCoefficient i j))) as [Hhit | Hmiss].
      * destruct Hhit as [_ Hdiv].
        assert (Hdiag : LucasBinomialCoefficient i j = 1)
          by (assert (Heq : j = i) by lia; rewrite Heq;
              exact (proj1 (proj2 (binomial_boundary_values__prefix_boundaries i i ltac:(lia))))).
        rewrite Hdiag in Hdiv.
        apply Z.mod_divide in Hdiv; [|lia].
        rewrite Z.mod_small in Hdiv by lia. lia.
      * reflexivity.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_4 : P2822_prepare_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  pose proof (p2822_mixed_read_unchanged__matrix_updates coeff (i-1) (j-1)
    (Array2.mixed_cell_def _ _ _ (proj1 (Hprefix (i-1) (j-1)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hread1.
  rewrite Hread1 in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates coeff (i-1) (j)
    (Array2.mixed_cell_def _ _ _ (proj1 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hread2.
  rewrite Hread2 in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j)
    (proj1 (proj2 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hctop.
  rewrite Hctop in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i) (j-1)
    (proj1 (proj2 (Hprefix (i) (j-1)
       ltac:(lia) ltac:(lia) ltac:(right; lia))))) as Hcleft.
  rewrite Hcleft in *.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j-1)
    (proj1 (proj2 (Hprefix (i-1) (j-1)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hcdiag.
  rewrite Hcdiag in *.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  assert (Hres : Z.rem (Array2.mixed_val (Znth (i - 1) coeff nil) (j - 1) +
                   Array2.mixed_val (Znth (i - 1) coeff nil) j) k =
                   LucasBinomialCoefficient i j mod k)
      by (eapply p2822_interior_residue__matrix_updates; try exact Hprefix; lia).
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    +
      assert (Hsel : (Z.leb j i) = true) by (apply Z.leb_le; lia).
      rewrite Hsel.
      exact Hres.
    +
      apply (p2822_interior_count__matrix_updates limit k i j coeff counts 0); [lia | lia | exact Hprefix | ].
      destruct (prop_dec (j <= i /\ (k | LucasBinomialCoefficient i j))) as [Hhit | Hmiss].
      * destruct Hhit as [_ Hdiv]. exfalso. apply PreH5.
        rewrite Hres. apply Z.mod_divide; [lia | exact Hdiv].
      * reflexivity.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_5 : P2822_prepare_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    + assert (Hsel : (Z.leb j i) = true) by (apply Z.leb_le; lia). rewrite Hsel.
      assert (Hi : i = 0) by lia. assert (Hj : j = 0) by lia.
      subst i j.
      rewrite (proj1 (binomial_boundary_values__prefix_boundaries 0 0 ltac:(lia))).
      symmetry. apply Z.mod_small. lia.
    + assert (Hi : i = 0) by lia. assert (Hj : j = 0) by lia.
      subst i j.
      exact (proj1 (rectangle_axes_zero__prefix_boundaries 0 0 k ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_6 : P2822_prepare_entail_wit_3_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i) (j-1)
    (proj1 (proj2 (Hprefix (i) (j-1)
       ltac:(lia) ltac:(lia) ltac:(right; lia))))) as Hcleft.
  rewrite Hcleft in *.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    +
      assert (Hsel : (Z.leb j i) = false) by (apply Z.leb_gt; lia).
      now rewrite Hsel.
    + assert (Hi : i = 0) by lia. subst i.
      pose proof (p2822_previous_count__matrix_updates limit k 0 j
        coeff counts 0 (j-1) Hprefix ltac:(lia) ltac:(lia)
        ltac:(right; lia)) as Hold.
      pose proof (proj1 (rectangle_axes_zero__prefix_boundaries 0 (j-1)
        k ltac:(lia) ltac:(lia) ltac:(lia))) as Hzero.
      rewrite (p2822_count_unique__matrix_updates _ _ _ _ _ Hold Hzero).
      exact (proj1 (rectangle_axes_zero__prefix_boundaries 0 j k
        ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_7 : P2822_prepare_entail_wit_3_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength choose_mod n m rows)
    end
  end.
  Intros_p Hcoeff_len.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      prop_apply_p (IntArray2.mixed_full_Zlength prefix n m rows)
    end
  end.
  Intros_p Hcounts_len.
  unfold Array2.replace_mixed_row in Hcoeff_len, Hcounts_len.
  repeat rewrite Zlength_replace_Znth in Hcoeff_len.
  repeat rewrite Zlength_replace_Znth in Hcounts_len.
  repeat match goal with
  | |- context [Znth ?r ?rows (@inhabitant _ ?instance)] =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  | H : context [Znth ?r ?rows (@inhabitant _ ?instance)] |- _ =>
      rewrite (Znth_indep rows r (@inhabitant _ instance) nil) in H by
        (unfold Array2.replace_mixed_row; repeat rewrite Zlength_replace_Znth; lia)
  end.
  match goal with H : PascalRectanglePrefix _ _ _ _ coeff counts |- _ =>
    rename H into Hprefix
  end.
  pose proof (p2822_mixed_read_unchanged__matrix_updates counts (i-1) (j)
    (proj1 (proj2 (Hprefix (i-1) (j)
       ltac:(lia) ltac:(lia) ltac:(left; lia))))) as Hctop.
  rewrite Hctop in *.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full choose_mod ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          choose_mod i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr choose_mod m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcoeff_width ]
    end
  end.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray2.mixed_full prefix ?n ?m ?rows] =>
      eapply (add_pure_split (Zlength (Znth i rows nil) = m));
      [ sep_apply (IntArray2.mixed_full_split_to_mixed_missing_i
          prefix i n m rows ltac:(lia));
        prop_apply_p (IntArray.mixed_full_Zlength
          (IntArray2.row_addr prefix m i) m (Znth i rows nil));
        Intros_p Hwidth; dump_pre_spatial; exact Hwidth
      | Intros_p Hcounts_width ]
    end
  end.
  unfold Array2.replace_mixed_row in Hcoeff_width, Hcounts_width.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcoeff_width by lia.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcounts_width by lia.
  match goal with |- ?P |-- _ =>
    match P with
    | context [IntArray2.mixed_full choose_mod _ _ ?coeff] =>
        match P with context [IntArray2.mixed_full prefix _ _ ?counts] =>
          Exists coeff counts
        end
    end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply p2822_pascal_matrix_write__matrix_updates; try lia; try exact Hprefix.
    +
      assert (Hsel : (Z.leb j i) = true) by (apply Z.leb_le; lia).
      rewrite Hsel.
      assert (Hj : j = 0) by lia. subst j.
      rewrite (proj1 (binomial_boundary_values__prefix_boundaries i 0 ltac:(lia))).
      symmetry; apply Z.mod_small; lia.
    + assert (Hj : j = 0) by lia. subst j.
      pose proof (p2822_previous_count__matrix_updates limit k i 0
        coeff counts (i-1) 0 Hprefix ltac:(lia) ltac:(lia)
        ltac:(left; lia)) as Hold.
      pose proof (proj2 (rectangle_axes_zero__prefix_boundaries (i-1) 0
        k ltac:(lia) ltac:(lia) ltac:(lia))) as Hzero.
      rewrite (p2822_count_unique__matrix_updates _ _ _ _ _ Hold Hzero).
      exact (proj2 (rectangle_axes_zero__prefix_boundaries i 0 k
        ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_P2822_prepare_entail_wit_4_split_goal_1 : P2822_prepare_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = limit + 1) by lia.
  subst j.
  unfold PascalRectanglePrefix in *.
  intros r c Hr Hc [Hrow | [Hrow Hcol]]; [|lia].
  apply PreH10; [exact Hr | exact Hc |].
  destruct (Z.eq_dec r i) as [Heq | Hneq].
  - right; split; lia.
  - left; lia.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_4 : P2822_prepare_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_return_wit_1_split_goal_1 : P2822_prepare_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = limit + 1) by lia.
  subst i.
  exact PreH8.
Qed.

Lemma proof_of_P2822_prepare_return_wit_1 : P2822_prepare_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_1_pure_split_goal_1 : P2822_prepare_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [coeff] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r coeff ?default) ?c =>
      rewrite (Znth_indep coeff r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [HcellResult _];
      eapply Array2.mixed_cell_def; exact HcellResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_1_pure : P2822_prepare_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_2_pure_split_goal_1 : P2822_prepare_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [coeff] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    pose proof (H (row - 1) (col - 1) ltac:(lia) ltac:(lia) ltac:(left; lia))
      as [Hcell _];
    pose proof (Array2.mixed_cell_def _ _ _ Hcell) as Hdef;
    rewrite (Znth_indep coeff (row - 1) inhabitant nil) by lia;
    rewrite <- (Array2.mixed_def_val _ _ Hdef);
    rewrite Array2.replace_mixed_row_roundtrip;
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r coeff ?default) ?c =>
      rewrite (Znth_indep coeff r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [HcellResult _];
      eapply Array2.mixed_cell_def; exact HcellResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_2_pure : P2822_prepare_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_7_pure_split_goal_1 : P2822_prepare_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [HdefResult _]];
      exact HdefResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_7_pure : P2822_prepare_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_7_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_8_pure_split_goal_1 : P2822_prepare_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [HdefResult _]];
      exact HdefResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_8_pure : P2822_prepare_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_8_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_9_pure_split_goal_1 : P2822_prepare_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [HdefResult _]];
      exact HdefResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_9_pure : P2822_prepare_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_9_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_10_pure_split_goal_1 : P2822_prepare_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [HdefResult _]];
      exact HdefResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_10_pure : P2822_prepare_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_10_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_11_pure_split_goal_1 : P2822_prepare_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [HdefResult _]];
      exact HdefResult
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_11_pure : P2822_prepare_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_11_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_12_pure_split_goal_1 : P2822_prepare_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- context [Array2.replace_mixed_row ?prev
            (replace_Znth ?readcol (Some (Array2.mixed_val (Znth ?prev counts ?default) ?readcol))
              (Znth ?prev counts ?default)) counts] =>
      pose proof (H prev readcol ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [Htop _]];
      rewrite (Znth_indep counts prev default nil) by lia;
      rewrite <- (Array2.mixed_def_val _ _ Htop);
      rewrite Array2.replace_mixed_row_roundtrip
    end;
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(right; lia))
        as [_ [Hleft _]];
      exact Hleft
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_12_pure : P2822_prepare_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_12_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_13_pure_split_goal_1 : P2822_prepare_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- context [Array2.replace_mixed_row ?prev
            (replace_Znth ?readcol (Some (Array2.mixed_val (Znth ?prev counts ?default) ?readcol))
              (Znth ?prev counts ?default)) counts] =>
      pose proof (H prev readcol ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [Htop _]];
      rewrite (Znth_indep counts prev default nil) by lia;
      rewrite <- (Array2.mixed_def_val _ _ Htop);
      rewrite Array2.replace_mixed_row_roundtrip
    end;
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(right; lia))
        as [_ [Hleft _]];
      exact Hleft
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_13_pure : P2822_prepare_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_13_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_14_pure_split_goal_1 : P2822_prepare_partial_solve_wit_14_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- context [Array2.replace_mixed_row ?prev
            (replace_Znth ?readcol (Some (Array2.mixed_val (Znth ?prev counts ?default) ?readcol))
              (Znth ?prev counts ?default)) counts] =>
      pose proof (H prev readcol ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [Htop _]];
      rewrite (Znth_indep counts prev default nil) by lia;
      rewrite <- (Array2.mixed_def_val _ _ Htop);
      rewrite Array2.replace_mixed_row_roundtrip
    end;
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(right; lia))
        as [_ [Hleft _]];
      exact Hleft
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_14_pure : P2822_prepare_partial_solve_wit_14_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_14_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_15_pure_split_goal_1 : P2822_prepare_partial_solve_wit_15_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- context [Array2.replace_mixed_row ?prev
            (replace_Znth ?readcol (Some (Array2.mixed_val (Znth ?prev counts ?default) ?readcol))
              (Znth ?prev counts ?default)) counts] =>
      pose proof (H prev readcol ltac:(lia) ltac:(lia) ltac:(left; lia))
        as [_ [Htop _]];
      rewrite (Znth_indep counts prev default nil) by lia;
      rewrite <- (Array2.mixed_def_val _ _ Htop);
      rewrite Array2.replace_mixed_row_roundtrip
    end;
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(right; lia))
        as [_ [Hleft _]];
      exact Hleft
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_15_pure : P2822_prepare_partial_solve_wit_15_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_15_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_16_pure_split_goal_1 : P2822_prepare_partial_solve_wit_16_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts
    |- context [IntArray2.mixed_full ?p ?nr ?nc ?stored] =>
    match stored with context [counts] => idtac end;
    prop_apply (IntArray2.mixed_full_Zlength p nr nc stored)
  end.
  Intros_p Hlength.
  unfold Array2.replace_mixed_row in Hlength.
  repeat rewrite replace_length__prefix_boundaries in Hlength.
  dump_pre_spatial.
  lazymatch goal with
  | H : PascalRectanglePrefix ?limit ?k ?row ?col ?coeff ?counts |- _ =>
    lazymatch goal with
    | |- Array2.mixed_def (Znth ?r counts ?default) ?c =>
      rewrite (Znth_indep counts r default nil) by lia;
      pose proof (H r c ltac:(lia) ltac:(lia) ltac:(right; lia))
        as [_ [Hleft _]];
      exact Hleft
    end
  end.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_16_pure : P2822_prepare_partial_solve_wit_16_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_16_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_17_pure_split_goal_1 : P2822_prepare_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k ?row j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop _]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft _]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Ddiag _]]
  end.
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts i inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  exact Ddiag.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_17_pure : P2822_prepare_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_17_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_18_pure_split_goal_1 : P2822_prepare_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k ?row j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop _]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft _]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Ddiag _]]
  end.
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts i inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  exact Ddiag.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_18_pure : P2822_prepare_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_18_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_19_pure_split_goal_1 : P2822_prepare_partial_solve_wit_19_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial. subst i.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k ?row j ?coeff counts |- _ =>
      destruct (Hprefix (j - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop _]];
      destruct (Hprefix j (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft _]];
      destruct (Hprefix (j - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Ddiag _]]
  end.
  rewrite (Znth_indep counts (j - 1) inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts j inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts (j - 1) inhabitant nil) by lia.
  exact Ddiag.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_19_pure : P2822_prepare_partial_solve_wit_19_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_19_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_20_pure_split_goal_1 : P2822_prepare_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.mixed_full prefix ?n 2001 ?rows] =>
      prop_apply (IntArray2.mixed_full_Zlength prefix n 2001 rows)
  end.
  Intros_p Hrows.
  dump_pre_spatial.
  unfold Array2.replace_mixed_row in Hrows.
  repeat rewrite Zlength_replace_Znth in Hrows.
  match goal with
  | Hprefix : PascalRectanglePrefix ?limit ?k ?row j ?coeff counts |- _ =>
      destruct (Hprefix (i - 1) j ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dtop _]];
      destruct (Hprefix i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Dleft _]];
      destruct (Hprefix (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))
        as [_ [Ddiag _]]
  end.
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dtop).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts i inhabitant nil) by lia.
  rewrite <- (Array2.mixed_def_val _ _ Dleft).
  rewrite Array2.replace_mixed_row_roundtrip.
  rewrite (Znth_indep counts (i - 1) inhabitant nil) by lia.
  exact Ddiag.
Qed.

Lemma proof_of_P2822_prepare_partial_solve_wit_20_pure : P2822_prepare_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_partial_solve_wit_20_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_query_return_wit_1_split_goal_1 : P2822_query_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  exact (proj2 (PreH9 n m ltac:(lia))).
Qed.

Lemma proof_of_P2822_query_return_wit_1_split_goal_spatial : P2822_query_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (PreH9 n m ltac:(lia))) as Hdef.
  rewrite <- (Array2.mixed_def_val _ _ Hdef).
  rewrite Array2.replace_mixed_row_roundtrip.
  cancel (IntArray2.mixed_full prefix (limit + 1) 2001 counts).
Qed.

Lemma proof_of_P2822_query_return_wit_1 : P2822_query_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_query_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_P2822_query_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_P2822_query_partial_solve_wit_1_pure_split_goal_1 : P2822_query_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  exact (proj1 (PreH15 n m ltac:(lia))).
Qed.

Lemma proof_of_P2822_query_partial_solve_wit_1_pure : P2822_query_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_query_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_P2822_return_wit_1_split_goal_1 : P2822_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH1 n m ltac:(lia) ltac:(lia) ltac:(left; lia))
    as [_ [Hdef _]].
  pose proof (initialized_matrix_row_default__result_projection
    counts n m inhabitant ltac:(lia) Hdef) as Hrow.
  rewrite Hrow.
  rewrite <- (Array2.mixed_def_val _ _ Hdef).
  rewrite <- Hrow.
  rewrite Array2.replace_mixed_row_roundtrip.
  exact PreH1.
Qed.

Lemma proof_of_P2822_return_wit_1_split_goal_2 : P2822_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH1 n m ltac:(lia) ltac:(lia) ltac:(left; lia))
    as [_ [Hdef Hcount]].
  rewrite (initialized_matrix_row_default__result_projection
    counts n m inhabitant ltac:(lia) Hdef).
  exact Hcount.
Qed.

Lemma proof_of_P2822_return_wit_1 : P2822_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_return_wit_1_split_goal_1.
  - Goal_apply proof_of_P2822_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_P2822_partial_solve_wit_2_pure_split_goal_1 : P2822_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (PreH9 n m ltac:(lia) ltac:(lia) ltac:(left; lia))
    as [_ [Hdef _]].
  rewrite (initialized_matrix_row_default__result_projection
    counts n m inhabitant ltac:(lia) Hdef).
  exact Hdef.
Qed.

Lemma proof_of_P2822_partial_solve_wit_2_pure : P2822_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_partial_solve_wit_2_pure_split_goal_1.
Qed.
