From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1040 Require Import P1040_goal.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1040 Require Import P1040_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1040.P1040_lib.
Local Open Scope sac.

Lemma proof_of_p1040_preorder_entail_wit_1_split_goal_spatial : p1040_preorder_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (IntArray2.full_split_to_missing_i root left 30 30 rs ltac:(lia)).
  sep_apply (IntArray.full_split_to_missing_i (IntArray2.row_addr root 30 left)
    right 30 (Znth left rs nil) 0 ltac:(lia)).
  unfold IntArray2.row_addr.
  cbn [poly_store].
  unfold MatrixGet.
  rewrite !Z.mul_assoc.
  cancel.
Qed.

Lemma proof_of_p1040_preorder_entail_wit_1 : p1040_preorder_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1040_preorder_entail_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_p1040_preorder_entail_wit_2_split_goal_1 : p1040_preorder_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RootsInRange rs left right |- _ =>
      exact (proj2 (H left right ltac:(lia) ltac:(lia)))
  end.
Qed.

Lemma proof_of_p1040_preorder_entail_wit_2_split_goal_2 : p1040_preorder_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : RootsInRange rs left right |- _ =>
      exact (proj1 (H left right ltac:(lia) ltac:(lia)))
  end.
Qed.

Lemma proof_of_p1040_preorder_entail_wit_2_split_goal_spatial : p1040_preorder_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MatrixGet.
  rewrite (replace_Znth_Znth right (Znth left rs nil) 0).
  pose proof (IntArray2.missing_i_merge_to_full root left 30 30 rs
    (Znth left rs nil) ltac:(lia)) as Hmerge.
  change (IntArray2.ElemArray.full (IntArray2.row_addr root 30 left)
    30 (Znth left rs nil)) with
    (IntArray.full (root + left * 30 * sizeof(INT)) 30
      (Znth left rs nil)) in Hmerge.
  rewrite !Z.mul_assoc.
  sep_apply Hmerge.
  rewrite (replace_Znth_Znth left rs nil).
  cancel.
Qed.

Lemma proof_of_p1040_preorder_entail_wit_2 : p1040_preorder_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1040_preorder_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_p1040_preorder_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_p1040_preorder_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_p1040_preorder_return_wit_1 : p1040_preorder_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength order 30 out_3). Intros.
  Exists out_3.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    eapply preorder_splice__preorder_compose; eauto; lia.
Qed.

Lemma proof_of_p1040_preorder_return_wit_2_split_goal_1 : p1040_preorder_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WrittenPreorder.
  exists EmptyTree.
  split; [simpl; lia |].
  split; [simpl; lia |].
  simpl Preorder.
  replace (pos + right - left + 1) with pos by lia.
  unfold sublist.
  replace (Z.to_nat (Zlength old)) with (length old) by
    (rewrite Zlength_correct; lia).
  rewrite firstn_all.
  simpl.
  symmetry.
  apply firstn_skipn.
Qed.

Lemma proof_of_p1040_preorder_return_wit_2 : p1040_preorder_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1040_preorder_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_p1040_preorder_partial_solve_wit_2_pure_split_goal_1 : p1040_preorder_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold RootsInRange in *.
  intros a b Hab Hb.
  eapply PreH15; lia.
Qed.

Lemma proof_of_p1040_preorder_partial_solve_wit_2_pure : p1040_preorder_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1040_preorder_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_p1040_preorder_partial_solve_wit_3_pure_split_goal_1 : p1040_preorder_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold RootsInRange in *.
  intros a b Hab Hb.
  eapply PreH19; lia.
Qed.

Lemma proof_of_p1040_preorder_partial_solve_wit_3_pure : p1040_preorder_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1040_preorder_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_1_split_goal_1 : P1040_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BuiltIntervals. intros; lia.
Qed.

Lemma proof_of_P1040_entail_wit_1 : P1040_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_2 : P1040_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss rs.
  split_pure_spatial.
  - sep_apply (UIntArray2.full_split_to_missing_i score i 30 30 ss ltac:(lia)).
    sep_apply (IntArray2.full_split_to_missing_i root i 30 30 rs ltac:(lia)).
    sep_apply (UIntArray.full_split_to_missing_i (UIntArray2.row_addr score 30 i)
      i 30 (Znth i ss nil) 0 ltac:(lia)).
    sep_apply (IntArray.full_split_to_missing_i (IntArray2.row_addr root 30 i)
      i 30 (Znth i rs nil) 0 ltac:(lia)).
    unfold UIntArray2.row_addr, IntArray2.row_addr, MatrixGet.
    cbn [poly_store]. rewrite !Z.mul_assoc. cancel.
  - split_pures; dump_pre_spatial; first [assumption|lia].
Qed.

Lemma proof_of_P1040_entail_wit_3 : P1040_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcast : unsigned_last_nbits (Znth i ws 0) 32 = Znth i ws 0).
  { unfold unsigned_last_nbits. apply Z.mod_small.
    match goal with H : forall k : Z, 1 <= k <= n -> _ |- _ =>
      specialize (H i ltac:(lia)); change (0 <= Znth i ws 0 < 4294967296); lia
    end. }
  rewrite Hcast, !diagonal_replace_shadow__diagonal.
  prop_apply (UIntArray2.missing_i_Zlength score i 0 30 30 ss).
  Intros_p Hss.
  prop_apply (IntArray2.missing_i_Zlength root i 0 30 30 rs).
  Intros_p Hrs.
  prop_apply (UIntArray.full_Zlength (score + i * (30 * sizeof(UINT))) 30
      (replace_Znth i (Znth i ws 0) (Znth i ss nil))).
  Intros_p Hsr.
  prop_apply (IntArray.full_Zlength (root + i * (30 * sizeof(INT))) 30
      (replace_Znth i i (Znth i rs nil))).
  Intros_p Hrr.
  rewrite Zlength_replace_Znth in Hsr, Hrr.
  Exists (MatrixSet ss i i (Znth i ws 0)) (MatrixSet rs i i i).
  split_pure_spatial.
  - replace (score + i * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 i)
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    replace (root + i * (30 * sizeof(INT))) with (IntArray2.row_addr root 30 i)
      by (unfold IntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    change (UIntArray.full (UIntArray2.row_addr score 30 i) 30
      (replace_Znth i (Znth i ws 0) (Znth i ss nil)))
      with (UIntArray2.ElemArray.full (UIntArray2.row_addr score 30 i) 30
        (replace_Znth i (Znth i ws 0) (Znth i ss nil))).
    change (IntArray.full (IntArray2.row_addr root 30 i) 30
      (replace_Znth i i (Znth i rs nil)))
      with (IntArray2.ElemArray.full (IntArray2.row_addr root 30 i) 30
        (replace_Znth i i (Znth i rs nil))).
    sep_apply (UIntArray2.missing_i_merge_to_full score i 30 30 ss
      (replace_Znth i (Znth i ws 0) (Znth i ss nil)) ltac:(lia)).
    sep_apply (IntArray2.missing_i_merge_to_full root i 30 30 rs
      (replace_Znth i i (Znth i rs nil)) ltac:(lia)).
    unfold MatrixSet. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply matrix_diagonal_update__diagonal; try lia; assumption.
Qed.

Lemma proof_of_P1040_entail_wit_4_split_goal_1 : P1040_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros lo hi Hlo Hhi Hwidth.
  match goal with H : BuiltIntervals _ _ _ _ 1 _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_P1040_entail_wit_4 : P1040_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_6_split_goal_1 : P1040_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RootPrefix. left. auto.
Qed.

Lemma proof_of_P1040_entail_wit_6 : P1040_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_7 : P1040_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss rs.
  split_pure_spatial.
  - unfold MatrixGet.
    cbn [poly_store].
    replace (score + left * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 left)
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray2.full_split_to_missing_i score left 30 30 ss); [| lia].
    sep_apply (UIntArray.full_split_to_missing_i (UIntArray2.row_addr score 30 left) (pivot - 1) 30 (Znth left ss nil) 0); [| lia].
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_P1040_entail_wit_8 : P1040_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss rs.
  split_pure_spatial.
  - unfold MatrixGet.
    cbn [poly_store].
    replace (score + left * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 left)
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray.missing_i_merge_to_full (UIntArray2.row_addr score 30 left) (pivot - 1) 30 (Znth (pivot - 1) (Znth left ss nil) 0) (Znth left ss nil)); [| lia].
    rewrite replace_Znth_Znth.
    change (UIntArray.full (UIntArray2.row_addr score 30 left) 30 (Znth left ss nil))
      with (UIntArray2.ElemArray.full (UIntArray2.row_addr score 30 left) 30 (Znth left ss nil)).
    sep_apply (UIntArray2.missing_i_merge_to_full score left 30 30 ss (Znth left ss nil)); [| lia].
    rewrite replace_Znth_Znth.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; unfold ChildScore; destruct (Z.leb_spec left (pivot - 1)); [reflexivity | lia].
Qed.

Lemma proof_of_P1040_entail_wit_9_1 : P1040_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss rs.
  split_pure_spatial.
  - unfold MatrixGet.
    cbn [poly_store].
    replace (score + (pivot + 1) * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 (pivot + 1))
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray2.full_split_to_missing_i score (pivot + 1) 30 30 ss); [| lia].
    sep_apply (UIntArray.full_split_to_missing_i (UIntArray2.row_addr score 30 (pivot + 1)) right 30 (Znth (pivot + 1) ss nil) 0); [| lia].
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_P1040_entail_wit_9_2 : P1040_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss rs.
  split_pure_spatial.
  - unfold MatrixGet.
    cbn [poly_store].
    replace (score + (pivot + 1) * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 (pivot + 1))
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray2.full_split_to_missing_i score (pivot + 1) 30 30 ss); [| lia].
    sep_apply (UIntArray.full_split_to_missing_i (UIntArray2.row_addr score 30 (pivot + 1)) right 30 (Znth (pivot + 1) ss nil) 0); [| lia].
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; unfold ChildScore; destruct (Z.leb_spec left (pivot - 1)); [lia | reflexivity].
Qed.

Lemma proof_of_P1040_entail_wit_10 : P1040_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ss rs.
  split_pure_spatial.
  - unfold MatrixGet.
    cbn [poly_store].
    replace (score + (pivot + 1) * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 (pivot + 1))
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray.missing_i_merge_to_full (UIntArray2.row_addr score 30 (pivot + 1)) right 30 (Znth right (Znth (pivot + 1) ss nil) 0) (Znth (pivot + 1) ss nil)); [| lia].
    rewrite replace_Znth_Znth.
    change (UIntArray.full (UIntArray2.row_addr score 30 (pivot + 1)) 30 (Znth (pivot + 1) ss nil))
      with (UIntArray2.ElemArray.full (UIntArray2.row_addr score 30 (pivot + 1)) 30 (Znth (pivot + 1) ss nil)).
    sep_apply (UIntArray2.missing_i_merge_to_full score (pivot + 1) 30 30 ss (Znth (pivot + 1) ss nil)); [| lia].
    rewrite replace_Znth_Znth.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; unfold ChildScore; destruct (Z.leb_spec (pivot + 1) right); [reflexivity | lia].
Qed.

Lemma proof_of_P1040_entail_wit_11_1_split_goal_1 : P1040_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (candidate_bounds__root_prefix ws ss rs n length left right pivot
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption)) as (Hl & Hr & Hcandidate).
  pose proof (ltac:(match goal with H : forall k : Z, _ -> 1 <= Znth k ws 0 <= 99 |- _ => exact (H pivot ltac:(lia)) end) : 1 <= Znth pivot ws 0 <= 99) as Hweight.
  subst left_score right_score.
  try (replace (left + length - 1) with right by lia).
  rewrite (unsigned_last_nbits_eq (Znth pivot ws 0) 32) in * by (change (0 <= Znth pivot ws 0 < 4294967296); lia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right) 32) in * by (change (0 <= ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right < 4294967296); nia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0) 32) in *
    by (change (0 <= ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0 < 4294967296); lia).
  apply root_prefix_improve__root_prefix with (best := best) (root := best_root); lia || assumption.
Qed.

Lemma proof_of_P1040_entail_wit_11_1_split_goal_2 : P1040_entail_wit_11_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (candidate_bounds__root_prefix ws ss rs n length left right pivot
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption)) as (Hl & Hr & Hcandidate).
  pose proof (ltac:(match goal with H : forall k : Z, _ -> 1 <= Znth k ws 0 <= 99 |- _ => exact (H pivot ltac:(lia)) end) : 1 <= Znth pivot ws 0 <= 99) as Hweight.
  subst left_score right_score.
  try (replace (left + length - 1) with right by lia).
  rewrite (unsigned_last_nbits_eq (Znth pivot ws 0) 32) by (change (0 <= Znth pivot ws 0 < 4294967296); lia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right) 32) by (change (0 <= ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right < 4294967296); nia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0) 32)
    by (change (0 <= ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0 < 4294967296); lia).
  lia.
Qed.

Lemma proof_of_P1040_entail_wit_11_1_split_goal_3 : P1040_entail_wit_11_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  apply (proj1 (unsigned_Lastnbits_range _ 32 ltac:(lia))).
Qed.

Lemma proof_of_P1040_entail_wit_11_1 : P1040_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1040_entail_wit_11_1_split_goal_1.
  - Goal_apply proof_of_P1040_entail_wit_11_1_split_goal_2.
  - Goal_apply proof_of_P1040_entail_wit_11_1_split_goal_3.
Qed.

Lemma proof_of_P1040_entail_wit_11_2_split_goal_1 : P1040_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (candidate_bounds__root_prefix ws ss rs n length left right pivot
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption)) as (Hl & Hr & Hcandidate).
  pose proof (ltac:(match goal with H : forall k : Z, _ -> 1 <= Znth k ws 0 <= 99 |- _ => exact (H pivot ltac:(lia)) end) : 1 <= Znth pivot ws 0 <= 99) as Hweight.
  subst left_score right_score.
  try (replace (left + length - 1) with right by lia).
  assert (Hempty : ChildScore ss (pivot + 1) right = 1).
  { unfold ChildScore. destruct (Z.leb (pivot + 1) right) eqn:E.
    - apply Z.leb_le in E. lia.
    - reflexivity. }
  rewrite Hempty in Hcandidate.
  rewrite (unsigned_last_nbits_eq (Znth pivot ws 0) 32) in * by (change (0 <= Znth pivot ws 0 < 4294967296); lia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0) 32) in *
    by (change (0 <= ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0 < 4294967296); lia).
  replace (ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0)
    with (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0)
    by (rewrite Hempty; reflexivity).
  apply root_prefix_improve__root_prefix with (best := best) (root := best_root); lia || assumption.
Qed.

Lemma proof_of_P1040_entail_wit_11_2_split_goal_2 : P1040_entail_wit_11_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (candidate_bounds__root_prefix ws ss rs n length left right pivot
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption)) as (Hl & Hr & Hcandidate).
  pose proof (ltac:(match goal with H : forall k : Z, _ -> 1 <= Znth k ws 0 <= 99 |- _ => exact (H pivot ltac:(lia)) end) : 1 <= Znth pivot ws 0 <= 99) as Hweight.
  subst left_score right_score.
  try (replace (left + length - 1) with right by lia).
  assert (Hempty : ChildScore ss (pivot + 1) right = 1).
  { unfold ChildScore. destruct (Z.leb (pivot + 1) right) eqn:E.
    - apply Z.leb_le in E. lia.
    - reflexivity. }
  rewrite Hempty in Hcandidate.
  rewrite (unsigned_last_nbits_eq (Znth pivot ws 0) 32) in * by (change (0 <= Znth pivot ws 0 < 4294967296); lia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0) 32) in *
    by (change (0 <= ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0 < 4294967296); lia).
  lia.
Qed.

Lemma proof_of_P1040_entail_wit_11_2 : P1040_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1040_entail_wit_11_2_split_goal_1.
  - Goal_apply proof_of_P1040_entail_wit_11_2_split_goal_2.
Qed.

Lemma proof_of_P1040_entail_wit_11_3_split_goal_1 : P1040_entail_wit_11_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (candidate_bounds__root_prefix ws ss rs n length left right pivot
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption)) as (Hl & Hr & Hcandidate).
  pose proof (ltac:(match goal with H : forall k : Z, _ -> 1 <= Znth k ws 0 <= 99 |- _ => exact (H pivot ltac:(lia)) end) : 1 <= Znth pivot ws 0 <= 99) as Hweight.
  subst left_score right_score.
  try (replace (left + length - 1) with right by lia).
  rewrite (unsigned_last_nbits_eq (Znth pivot ws 0) 32) in * by (change (0 <= Znth pivot ws 0 < 4294967296); lia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right) 32) in * by (change (0 <= ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right < 4294967296); nia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0) 32) in *
    by (change (0 <= ChildScore ss left (pivot - 1) * ChildScore ss (pivot + 1) right + Znth pivot ws 0 < 4294967296); lia).
  apply root_prefix_keep__root_prefix; lia || assumption.
Qed.

Lemma proof_of_P1040_entail_wit_11_3 : P1040_entail_wit_11_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_entail_wit_11_3_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_11_4_split_goal_1 : P1040_entail_wit_11_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (candidate_bounds__root_prefix ws ss rs n length left right pivot
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption)) as (Hl & Hr & Hcandidate).
  pose proof (ltac:(match goal with H : forall k : Z, _ -> 1 <= Znth k ws 0 <= 99 |- _ => exact (H pivot ltac:(lia)) end) : 1 <= Znth pivot ws 0 <= 99) as Hweight.
  subst left_score right_score.
  try (replace (left + length - 1) with right by lia).
  assert (Hempty : ChildScore ss (pivot + 1) right = 1).
  { unfold ChildScore. destruct (Z.leb (pivot + 1) right) eqn:E.
    - apply Z.leb_le in E. lia.
    - reflexivity. }
  rewrite Hempty in Hcandidate.
  rewrite (unsigned_last_nbits_eq (Znth pivot ws 0) 32) in * by (change (0 <= Znth pivot ws 0 < 4294967296); lia).
  rewrite (unsigned_last_nbits_eq (ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0) 32) in *
    by (change (0 <= ChildScore ss left (pivot - 1) * 1 + Znth pivot ws 0 < 4294967296); lia).
  apply root_prefix_keep__root_prefix.
  - assumption.
  - rewrite Hempty. lia.
Qed.

Lemma proof_of_P1040_entail_wit_11_4 : P1040_entail_wit_11_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_entail_wit_11_4_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_12 : P1040_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace pivot with (right + 1) in * by lia.
  Exists ss rs.
  split_pure_spatial.
  - unfold MatrixGet. cbn [poly_store].
    replace (score + left * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 left)
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    replace (root + left * (30 * sizeof(INT))) with (IntArray2.row_addr root 30 left)
      by (unfold IntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray2.full_split_to_missing_i score left 30 30 ss); [|lia].
    sep_apply (UIntArray.full_split_to_missing_i (UIntArray2.row_addr score 30 left)
      right 30 (Znth left ss nil) 0); [|lia].
    sep_apply (IntArray2.full_split_to_missing_i root left 30 30 rs); [|lia].
    sep_apply (IntArray.full_split_to_missing_i (IntArray2.row_addr root 30 left)
      right 30 (Znth left rs nil) 0); [|lia].
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_P1040_entail_wit_13 : P1040_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (UIntArray2.missing_i_Zlength score left 0 30 30 ss).
  Intros_p Hss.
  prop_apply (IntArray2.missing_i_Zlength root left 0 30 30 rs).
  Intros_p Hrs.
  prop_apply (UIntArray.missing_i_Zlength (score + left * (30 * sizeof(UINT)))
    right 0 30 (Znth left ss nil)).
  Intros_p HrowS.
  prop_apply (IntArray.missing_i_Zlength (root + left * (30 * sizeof(INT)))
    right 0 30 (Znth left rs nil)).
  Intros_p HrowR.
  Exists (MatrixSet ss left right best) (MatrixSet rs left right best_root).
  split_pure_spatial.
  - unfold MatrixSet. cbn [poly_store].
    replace (score + left * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 left)
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    replace (root + left * (30 * sizeof(INT))) with (IntArray2.row_addr root 30 left)
      by (unfold IntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    sep_apply (UIntArray.missing_i_merge_to_full (UIntArray2.row_addr score 30 left)
      right 30 best (Znth left ss nil)); [|lia].
    change (UIntArray.full (UIntArray2.row_addr score 30 left) 30 (replace_Znth right best (Znth left ss nil)))
      with (UIntArray2.ElemArray.full (UIntArray2.row_addr score 30 left) 30 (replace_Znth right best (Znth left ss nil))).
    sep_apply (UIntArray2.missing_i_merge_to_full score left 30 30 ss
      (replace_Znth right best (Znth left ss nil))); [|lia].
    sep_apply (IntArray.missing_i_merge_to_full (IntArray2.row_addr root 30 left)
      right 30 best_root (Znth left rs nil)); [|lia].
    change (IntArray.full (IntArray2.row_addr root 30 left) 30 (replace_Znth right best_root (Znth left rs nil)))
      with (IntArray2.ElemArray.full (IntArray2.row_addr root 30 left) 30 (replace_Znth right best_root (Znth left rs nil))).
    sep_apply (IntArray2.missing_i_merge_to_full root left 30 30 rs
      (replace_Znth right best_root (Znth left rs nil))); [|lia].
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply built_interval_step__interval_update; try eassumption; try lia.
    intros i Hi.
    match goal with H : forall k, 1 <= k <= n -> _ |- _ => pose proof (H i Hi); lia end.
Qed.

Lemma proof_of_P1040_entail_wit_14_split_goal_1 : P1040_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros a b Hab Hbn Hlen.
  match goal with H : BuiltIntervals _ _ _ _ _ _ |- _ =>
    apply H; [assumption | assumption | lia]
  end.
Qed.

Lemma proof_of_P1040_entail_wit_14 : P1040_entail_wit_14.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_entail_wit_14_split_goal_1.
Qed.

Lemma proof_of_P1040_entail_wit_15 : P1040_entail_wit_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (length = n + 1) by lia.
  subst length.
  Exists ss rs.
  sep_apply (UIntArray2.full_split_to_missing_i score 1 30 30 ss); [|lia].
  change (UIntArray2.ElemArray.full (UIntArray2.row_addr score 30 1) 30 (Znth 1 ss nil))
    with (UIntArray.full (UIntArray2.row_addr score 30 1) 30 (Znth 1 ss nil)).
  sep_apply (UIntArray.full_split_to_missing_i (UIntArray2.row_addr score 30 1)
    n 30 (Znth 1 ss nil) 0); [|lia].
  unfold MatrixGet, UIntArray2.row_addr.
  rewrite ?Z.mul_assoc.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
Qed.

Lemma proof_of_P1040_return_wit_1 : P1040_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength order 30 out).
  prop_apply (UIntArray.full_Zlength (score + 1 * (30 * sizeof(UINT))) 30
    (replace_Znth n (MatrixGet ss 1 n) (Znth 1 ss nil))).
  Intros.
  assert (Hrow : 0 <= n < Zlength (Znth 1 ss nil)).
  { match goal with H : Zlength (replace_Znth _ _ _) = _ |- _ =>
    rewrite Zlength_replace_Znth in H; lia end. }
  assert (Hsame : replace_Znth n (MatrixGet ss 1 n) (Znth 1 ss nil) = Znth 1 ss nil).
  { unfold MatrixGet. apply replace_Znth_Znth. }
  rewrite Hsame.
  Exists ss rs out.
  split_pure_spatial.
  - replace (score + 1 * (30 * sizeof(UINT))) with (UIntArray2.row_addr score 30 1)
      by (unfold UIntArray2.row_addr; rewrite Z.mul_assoc; reflexivity).
    change (UIntArray.full (UIntArray2.row_addr score 30 1) 30 (Znth 1 ss nil))
      with (UIntArray2.ElemArray.full (UIntArray2.row_addr score 30 1) 30 (Znth 1 ss nil)).
    sep_apply (UIntArray2.missing_i_merge_to_full score 1 30 30 ss (Znth 1 ss nil)); [|lia].
    rewrite replace_Znth_Znth. cancel.
  - dump_pre_spatial.
    change (MaximumBinaryTreeScore ws n (MatrixGet ss 1 n) (sublist 1 (n + 1) out)).
    match goal with
    | H : WrittenPreorder _ _ _ _ _ _ |- _ => destruct H as [t [Hit [Huses Hout]]]
    end.
    match goal with
    | H : BuiltIntervals _ _ _ _ _ _ |- _ =>
      pose proof (proj1 (H 1 n ltac:(lia) ltac:(lia) ltac:(left; lia))) as Hmax;
      pose proof (score_follows_roots__best_result ws ss rs n t 1 n H
        ltac:(lia) ltac:(lia) Huses) as Hscore
    end.
    unfold ChildScore in Hscore.
    rewrite (proj2 (Z.leb_le 1 n)) in Hscore by lia.
    split; [exact Hmax |].
    exists t. repeat split; try assumption.
    symmetry. eapply written_output_slice__best_result; eauto; lia.
Qed.

Lemma proof_of_P1040_partial_solve_wit_6_pure_split_goal_1 : P1040_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold RootsInRange. intros a b Hab Hb.
  match goal with
  | H : BuiltIntervals _ _ _ _ _ _ |- _ =>
    exact (proj1 (proj2 (H a b Hab Hb ltac:(left; lia))))
  end.
Qed.

Lemma proof_of_P1040_partial_solve_wit_6_pure : P1040_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1040_partial_solve_wit_6_pure_split_goal_1.
Qed.
