From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Import longest_common_sequence_goal.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Import longest_common_sequence_c_program.
#[local] Existing Instance longest_common_sequence_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Import longest_common_sequence_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence.longest_common_sequence_lib.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.seg IntArray.undef_full IntArray.undef_seg IntArray.mixed_full IntArray.mixed_seg.

Lemma scratch_full_tail_undef : forall x k cap l,
  0 <= k <= cap ->
  IntArray.full x k l ** IntArray.undef_seg x k cap |-- IntArray.undef_full x cap.
Proof.
  intros x k cap l Hk.
  sep_apply (IntArray.full_to_undef_full x k l).
  sep_apply (IntArray.undef_full_to_undef_seg x k).
  sep_apply (IntArray.undef_seg_merge_to_undef_full x 0 k cap Hk).
  replace (x + 0 * sizeof (INT)) with x by lia.
  replace (cap - 0) with cap by lia. LLM_pre_process ltac:(lia || int_auto).
Qed.
Lemma scratch_undef_full_split : forall x k cap,
  0 <= k <= cap ->
  IntArray.undef_full x cap |-- IntArray.undef_full x k ** IntArray.undef_seg x k cap.
Proof.
  intros x k cap Hk.
  sep_apply (IntArray.undef_full_split_to_undef_seg x k cap Hk).
  sep_apply (IntArray.undef_seg_to_undef_full x 0 k).
  replace (x + 0 * sizeof (INT)) with x by lia.
  replace (k - 0) with k by lia. LLM_pre_process ltac:(lia || int_auto).
Qed.

Ltac lcsn_pack :=
  repeat match goal with
  | H : LCSNColumnProgress ?m ?t ?n ?i |- _ =>
    let F := fresh "HF" in assert (F : LCSNColumnProgressFacts m t n i) by (apply lcsn_column_facts; try lia; assumption); clear H; rename F into H
  | H : LCSNBoundaryProgress ?m ?t ?n ?j |- _ =>
    let F := fresh "HF" in assert (F : LCSNBoundaryProgressFacts m t n j) by (apply lcsn_boundary_facts; try lia; assumption); clear H; rename F into H
  | H : LCSNRowsProgress ?xs ?ys ?m ?t ?n ?i |- _ =>
    let F := fresh "HF" in assert (F : LCSNRowsProgressFacts xs ys m t n i) by (apply lcsn_rows_facts; try lia; assumption); clear H; rename F into H
  | H : LCSNRowProgress ?xs ?ys ?m ?t ?n ?i ?j |- _ =>
    let F := fresh "HF" in assert (F : LCSNRowProgressFacts xs ys m t n i j) by (apply lcsn_row_facts; try lia; assumption); clear H; rename F into H
  end.
Ltac lcsn_public :=
  repeat match goal with
  | H : LCSNColumnProgressFacts ?m ?t ?n ?i |- _ =>
    match goal with _ : LCSNColumnProgress m t n i |- _ => fail 1 | _ =>
    let A := fresh "Hmlen" in let B := fresh "Htlen" in let C := fresh "Hpublic" in destruct (lcsn_column_public m t n i ltac:(lia) H) as [A [B C]] end
  | H : LCSNBoundaryProgressFacts ?m ?t ?n ?j |- _ =>
    match goal with _ : LCSNBoundaryProgress m t n j |- _ => fail 1 | _ =>
    let A := fresh "Hmlen" in let B := fresh "Htlen" in let C := fresh "Hpublic" in destruct (lcsn_boundary_public m t n j ltac:(lia) ltac:(lia) H) as [A [B C]] end
  | H : LCSNRowsProgressFacts ?xs ?ys ?m ?t ?n ?i |- _ =>
    match goal with _ : LCSNRowsProgress xs ys m t n i |- _ => fail 1 | _ =>
    let A := fresh "Hmlen" in let B := fresh "Htlen" in let C := fresh "Hpublic" in destruct (lcsn_rows_public xs ys m t n i ltac:(lia) ltac:(lia) H) as [A [B C]] end
  | H : LCSNRowProgressFacts ?xs ?ys ?m ?t ?n ?i ?j |- _ =>
    match goal with _ : LCSNRowProgress xs ys m t n i j |- _ => fail 1 | _ =>
    let A := fresh "Hmlen" in let B := fresh "Htlen" in let C := fresh "Hpublic" in destruct (lcsn_row_public xs ys m t n i j ltac:(lia) ltac:(lia) H) as [A [B C]] end
  end.
Ltac lcsn_shape :=
  first [assumption | rewrite !Zlength_replace_Znth; assumption |
    rewrite Zlength_correct, repeat_length, Z2Nat.id by nia; reflexivity].

Lemma proof_of_longest_common_sequence_entail_wit_2_split_goal_1 : longest_common_sequence_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_8_split_goal_1 : longest_common_sequence_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_8_split_goal_2 : longest_common_sequence_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_8_split_goal_3 : longest_common_sequence_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_1_split_goal_1 : longest_common_sequence_which_implies_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_diagonal_observation__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_1_split_goal_2 : longest_common_sequence_which_implies_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_diagonal_observation__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_1_split_goal_3 : longest_common_sequence_which_implies_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_diagonal_observation__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_1_split_goal_4 : longest_common_sequence_which_implies_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_diagonal_observation__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_1_split_goal_spatial : longest_common_sequence_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof
    (lcsn_diagonal_observation__read_exposure
       xs ys mixed_table table_l n i j
       PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  destruct Hobs as [Hcurrent [Hdiagonal Hdiag_bound]].
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex
    in Hcurrent, Hdiagonal.
  pose proof PreH5 as Hshape.
  unfold LCSNRowProgressFacts, LCSNLogicalTableShape in Hshape.
  destruct Hshape as [[Hmixed_length Htable_length] Hshape_rest].
  set (diag := (n + 1) * (i - 1) + (j - 1)).
  set (current := (n + 1) * i + j).
  set (total := (n + 1) * (n + 1)).
  assert (Hdiag : Znth diag mixed_table None =
                  Some (Znth diag table_l 0)).
  { subst diag. replace ((n + 1) * (i - 1)) with
      ((i - 1) * (n + 1)) by nia. exact Hdiagonal. }
  assert (Hcur : Znth current mixed_table None = None).
  { subst current. replace ((n + 1) * i) with
      (i * (n + 1)) by nia. exact Hcurrent. }
  assert (Hlen : Zlength mixed_table = total).
  { subst total. exact Hmixed_length. }
  assert (Hdiag_bound_index :
    0 <= Znth diag table_l 0 <= n).
  { unfold LCSNCellIndex in Hdiag_bound.
    unfold diag.
    replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
    exact Hdiag_bound. }
  assert (Hdiag_nonneg : 0 <= diag).
  { unfold diag.
    assert (0 <= (n + 1) * (i - 1)) by
      (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Hdiag_before_current : diag + 1 <= current).
  { unfold diag, current. nia. }
  assert (Hcurrent_before_total : current + 1 <= total).
  { unfold current, total.
    assert (0 <= (n + 1) * (n - i)) by
      (apply Z.mul_nonneg_nonneg; lia).
    nia. }
  sep_apply_l_atomic
      (IntArray.mixed_full_split_to_mixed_seg (&("table")) diag total mixed_table).
    + dump_pre_spatial. lia.
    +
    sep_apply_l_atomic
      (IntArray.mixed_seg_split_to_mixed_seg (&("table")) diag (diag + 1) total
         (sublist diag total mixed_table));
      [dump_pre_spatial; lia |].
    assert (Hdiag_slice :
      sublist 0 (diag + 1 - diag) (sublist diag total mixed_table) =
      Some (Znth diag table_l 0) :: nil).
    { rewrite Zsublist_Zsublist by nia.
      replace (0 + diag) with diag by lia.
      replace (diag + 1 - diag + diag) with (diag + 1) by lia.
      rewrite (@sublist_single (option Z) None diag mixed_table) by nia.
      rewrite Hdiag. reflexivity. }
    assert (Hafter_diag_slice :
      sublist (diag + 1 - diag) (total - diag)
        (sublist diag total mixed_table) =
      sublist (diag + 1) total mixed_table).
    { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
    rewrite Hdiag_slice, Hafter_diag_slice.
    rewrite (IntArray.mixed_seg_unfold (&("table")) diag (diag + 1) nil
               (Some (Znth diag table_l 0))).
    rewrite (IntArray.mixed_seg_empty (&("table")) (diag + 1)).
    Intros_p Hempty_diag.
    sep_apply_l_atomic
      (IntArray.mixed_seg_split_to_mixed_seg (&("table")) (diag + 1) current total
         (sublist (diag + 1) total mixed_table));
      [dump_pre_spatial; lia |].
    assert (Hmiddle_slice :
      sublist 0 (current - (diag + 1))
        (sublist (diag + 1) total mixed_table) =
      sublist (diag + 1) current mixed_table).
    { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
    assert (Hafter_middle_slice :
      sublist (current - (diag + 1)) (total - (diag + 1))
        (sublist (diag + 1) total mixed_table) =
      sublist current total mixed_table).
    { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
    rewrite Hmiddle_slice, Hafter_middle_slice.
    assert (Hcurrent_slice :
      sublist current total mixed_table =
      None :: sublist (current + 1) total mixed_table).
    { rewrite (sublist_split current total (current + 1) mixed_table)
        by nia.
      rewrite (@sublist_single (option Z) None current mixed_table) by nia.
      rewrite Hcur. reflexivity. }
    rewrite Hcurrent_slice.
    rewrite (IntArray.mixed_seg_unfold (&("table")) current total
               (sublist (current + 1) total mixed_table) None).
    sep_apply_l_atomic (IntArray.undef_seg_single (&("table")) current).
    subst diag current total.
    cancel.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_2_split_goal_1 : longest_common_sequence_which_implies_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_neighbor_observations__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_2_split_goal_2 : longest_common_sequence_which_implies_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_neighbor_observations__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_2_split_goal_3 : longest_common_sequence_which_implies_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof (lcsn_diagonal_observation__read_exposure xs ys mixed_table table_l n i j PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex in Hobs.
  replace ((n + 1) * (i - 1)) with ((i - 1) * (n + 1)) by nia.
  replace ((n + 1) * i) with (i * (n + 1)) by nia.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_2_split_goal_spatial : longest_common_sequence_which_implies_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  pose proof
    (lcsn_neighbor_observations__read_exposure
       xs ys mixed_table table_l n i j
       PreH1 PreH2 PreH3 PreH4 PreH5) as Hobs.
  destruct Hobs as [Hcurrent [Habove Hleft]].
  unfold LCSNCellUndefined, LCSNCellInitialized, LCSNCellIndex
    in Hcurrent, Habove, Hleft.
  pose proof PreH5 as Hshape.
  unfold LCSNRowProgressFacts, LCSNLogicalTableShape in Hshape.
  destruct Hshape as [[Hmixed_length Htable_length] Hshape_rest].
  set (above := (n + 1) * (i - 1) + j).
  set (left := (n + 1) * i + (j - 1)).
  set (current := (n + 1) * i + j).
  set (total := (n + 1) * (n + 1)).
  assert (Habove_idx : Znth above mixed_table None =
                       Some (Znth above table_l 0)).
  { subst above. replace ((n + 1) * (i - 1)) with
      ((i - 1) * (n + 1)) by nia. exact Habove. }
  assert (Hleft_idx : Znth left mixed_table None =
                      Some (Znth left table_l 0)).
  { subst left. replace ((n + 1) * i) with
      (i * (n + 1)) by nia. exact Hleft. }
  assert (Hcur : Znth current mixed_table None = None).
  { subst current. replace ((n + 1) * i) with
      (i * (n + 1)) by nia. exact Hcurrent. }
  assert (Hlen : Zlength mixed_table = total).
  { subst total. exact Hmixed_length. }
  assert (Habove_nonneg : 0 <= above).
  { unfold above.
    assert (0 <= (n + 1) * (i - 1)) by
      (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Habove_before_left : above + 1 <= left).
  { unfold above, left.
    assert (1 <= n) by lia.
    nia. }
  assert (Hleft_current : left + 1 = current).
  { unfold left, current. lia. }
  assert (Hcurrent_before_total : current + 1 <= total).
  { unfold current, total.
    assert (0 <= (n + 1) * (n - i)) by
      (apply Z.mul_nonneg_nonneg; lia).
    nia. }
  sep_apply_l_atomic
      (IntArray.mixed_full_split_to_mixed_seg (&("table")) above total mixed_table).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic
        (IntArray.mixed_seg_split_to_mixed_seg (&("table")) above (above + 1) total
           (sublist above total mixed_table));
        [dump_pre_spatial; lia |].
      assert (Habove_slice :
        sublist 0 (above + 1 - above) (sublist above total mixed_table) =
        Some (Znth above table_l 0) :: nil).
      { rewrite Zsublist_Zsublist by nia.
        replace (0 + above) with above by lia.
        replace (above + 1 - above + above) with (above + 1) by lia.
        rewrite (@sublist_single (option Z) None above mixed_table) by nia.
        rewrite Habove_idx. reflexivity. }
      assert (Hafter_above_slice :
        sublist (above + 1 - above) (total - above)
          (sublist above total mixed_table) =
        sublist (above + 1) total mixed_table).
      { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
      rewrite Habove_slice, Hafter_above_slice.
      rewrite (IntArray.mixed_seg_unfold (&("table")) above (above + 1) nil
                 (Some (Znth above table_l 0))).
      rewrite (IntArray.mixed_seg_empty (&("table")) (above + 1)).
      Intros_p Hempty_above.
      sep_apply_l_atomic
        (IntArray.mixed_seg_split_to_mixed_seg (&("table")) (above + 1) left total
           (sublist (above + 1) total mixed_table));
        [dump_pre_spatial; lia |].
      assert (Hmiddle_slice :
        sublist 0 (left - (above + 1))
          (sublist (above + 1) total mixed_table) =
        sublist (above + 1) left mixed_table).
      { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
      assert (Hafter_middle_slice :
        sublist (left - (above + 1)) (total - (above + 1))
          (sublist (above + 1) total mixed_table) =
        sublist left total mixed_table).
      { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
      rewrite Hmiddle_slice, Hafter_middle_slice.
      sep_apply_l_atomic
        (IntArray.mixed_seg_split_to_mixed_seg (&("table")) left (left + 1) total
           (sublist left total mixed_table));
        [dump_pre_spatial; lia |].
      assert (Hleft_slice :
        sublist 0 (left + 1 - left) (sublist left total mixed_table) =
        Some (Znth left table_l 0) :: nil).
      { rewrite Zsublist_Zsublist by nia.
        replace (0 + left) with left by lia.
        replace (left + 1 - left + left) with (left + 1) by lia.
        rewrite (@sublist_single (option Z) None left mixed_table) by nia.
        rewrite Hleft_idx. reflexivity. }
      assert (Hafter_left_slice :
        sublist (left + 1 - left) (total - left)
          (sublist left total mixed_table) =
        sublist (left + 1) total mixed_table).
      { rewrite Zsublist_Zsublist by nia. f_equal; nia. }
      rewrite Hleft_slice, Hafter_left_slice.
      rewrite (IntArray.mixed_seg_unfold (&("table")) left (left + 1) nil
                 (Some (Znth left table_l 0))).
      rewrite (IntArray.mixed_seg_empty (&("table")) (left + 1)).
      Intros_p Hempty_left.
      rewrite Hleft_current.
      assert (Hcurrent_slice :
        sublist current total mixed_table =
        None :: sublist (current + 1) total mixed_table).
      { rewrite (sublist_split current total (current + 1) mixed_table)
          by nia.
        rewrite (@sublist_single (option Z) None current mixed_table) by nia.
        rewrite Hcur. reflexivity. }
      rewrite Hcurrent_slice.
      rewrite (IntArray.mixed_seg_unfold (&("table")) current total
                 (sublist (current + 1) total mixed_table) None).
      sep_apply_l_atomic (IntArray.undef_seg_single (&("table")) current).
      subst above left current total.
      cancel.
Qed.
