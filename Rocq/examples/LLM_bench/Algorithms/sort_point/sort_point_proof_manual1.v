From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import MonotonicList.
From SimpleC.EE.LLM_bench.Algorithms.sort_point Require Import sort_point_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_lib.
Local Open Scope sac.


(** Range wrappers are used only as compatibility facts inside proofs; the C
    interface exposes the individual Forall and scalar range conditions. *)
Ltac point_pose T tac :=
  match goal with
  | _ : T |- _ => fail 1
  | _ => let HH := fresh "Hpoint" in assert T as HH by tac
  end.
Ltac point_prepare :=
  repeat first
  [ multimatch goal with
    | H1 : Forall (Z.le (-10000)) (map point_x ?pts),
      H2 : Forall (Z.ge 10000) (map point_x ?pts),
      H3 : Forall (Z.le (-10000)) (map point_y ?pts),
      H4 : Forall (Z.ge 10000) (map point_y ?pts) |- _ =>
      point_pose (PointCoordsBound pts)
        ltac:(apply (proj2 (PointCoordsBound_fields pts)); auto)
    end
  | multimatch goal with
    | H : PointCoordsBound (?p :: ?pts) |- _ =>
      point_pose (PointCoordsBound pts)
        ltac:(exact (proj2 (PointCoordsBound_cons_parts p pts H)))
    end
  | multimatch goal with
    | H : PointCoordsBound (?p :: ?pts) |- _ =>
      point_pose (CoordInBounds (point_x p) /\ CoordInBounds (point_y p))
        ltac:(exact (proj1 (PointCoordsBound_cons_parts p pts H)))
    end
  | multimatch goal with
    | H : PointRangeSortResult ?gp ?flat ?out ?lo ?hi,
      HF : FlatPoints ?flat ?before |- _ =>
      point_pose (PointPermutation before out) ltac:(exact (proj1 (H before HF)))
    end
  | multimatch goal with
    | HP : PointPermutation ?before ?after, HB : PointCoordsBound ?before |- _ =>
      point_pose (PointCoordsBound after)
        ltac:(eapply PointCoordsBound_permutation; [exact HP | exact HB])
    end
  | multimatch goal with
    | HP : PointPermutation ?before ?after, HB : PointCoordsBound (?gp :: ?before) |- _ =>
      point_pose (PointCoordsBound (gp :: after))
        ltac:(eapply PointCoordsBound_permutation; [apply perm_skip; exact HP | exact HB])
    end
  | multimatch goal with
    | HP : PointPermutation ?before ?after |- _ =>
      point_pose (Zlength before = Zlength after)
        ltac:(rewrite !Zlength_correct; rewrite (Permutation_length HP); reflexivity)
    end
  | multimatch goal with
    | HE : mk_point ?x ?y = Znth ?index ?pts default_point,
      HB : PointCoordsBound ?pts |- _ =>
      point_pose (CoordInBounds x /\ CoordInBounds y)
        ltac:(pose proof (point_coords_bound_lookup pts index ltac:(lia) HB) as HH;
              rewrite <- HE in HH; exact HH)
    end
  | multimatch goal with
    | HF : FlatPoints ?flat ?pts |- _ =>
      point_pose (Zlength flat = 2 * Zlength pts) ltac:(exact (proj1 HF))
    end
  | multimatch goal with
    | HF : FlatPoints ?flat ?pts, HB : PointCoordsBound ?pts |- _ =>
      point_pose (Forall (Z.le (-10000)) flat)
        ltac:(exact (proj1 (proj1 (PointCoordsBound_flat flat pts HF) HB)))
    end
  | multimatch goal with
    | HF : FlatPoints ?flat ?pts, HB : PointCoordsBound ?pts |- _ =>
      point_pose (Forall (Z.ge 10000) flat)
        ltac:(exact (proj2 (proj1 (PointCoordsBound_flat flat pts HF) HB)))
    end
  | multimatch goal with
    | HF : FlatPoints ?flat ?pts,
      HL : Forall (Z.le (-10000)) ?flat,
      HU : Forall (Z.ge 10000) ?flat |- _ =>
      point_pose (PointCoordsBound pts)
        ltac:(apply (proj2 (PointCoordsBound_flat flat pts HF)); auto)
    end
  | multimatch goal with
    | HB : PointCoordsBound ?pts |- _ =>
      point_pose (Forall (Z.le (-10000)) (map point_x pts))
        ltac:(exact (proj1 (proj1 (PointCoordsBound_fields pts) HB)))
    end
  | multimatch goal with
    | HB : PointCoordsBound ?pts |- _ =>
      point_pose (Forall (Z.ge 10000) (map point_x pts))
        ltac:(exact (proj1 (proj2 (proj1 (PointCoordsBound_fields pts) HB))))
    end
  | multimatch goal with
    | HB : PointCoordsBound ?pts |- _ =>
      point_pose (Forall (Z.le (-10000)) (map point_y pts))
        ltac:(exact (proj1 (proj2 (proj2 (proj1 (PointCoordsBound_fields pts) HB)))))
    end
  | multimatch goal with
    | HB : PointCoordsBound ?pts |- _ =>
      point_pose (Forall (Z.ge 10000) (map point_y pts))
        ltac:(exact (proj2 (proj2 (proj2 (proj1 (PointCoordsBound_fields pts) HB)))))
    end
  | multimatch goal with
    | H : PolarCmpResult ?gp ?a ?b ?ret |- _ =>
      point_pose (-1 <= ret <= 1) ltac:(eapply PolarCmpResult_range; exact H)
    end
  ].
Ltac point_ranges :=
  try dump_pre_spatial;
  point_prepare;
  first [assumption | idtac];
  try match goal with
  | |- PointMemoryModel (mk_point ?gx ?gy) ?flat ?n =>
      eapply PointFlatModel_safe_legacy; [eassumption | lia | lia | lia | eassumption | eassumption]
  | HF : FlatPoints ?flat ?pts |- PointFlatModel ?flat =>
      exists pts; exact HF
  | |- CoordInBounds _ => unfold CoordInBounds
  end;
  repeat match goal with
  | H : CoordInBounds _ |- _ => unfold CoordInBounds in H
  | H : CoordInBounds _ /\ CoordInBounds _ |- _ => unfold CoordInBounds in H; destruct H
  end;
  repeat match goal with
  | H : @Forall Z ?P ?l |- _ => rewrite (Forall_Znth P 0 l) in H
  end;
  repeat match goal with
  | H : forall index : Z, _ -> ?P (Znth index ?l 0) |- context [Znth ?index ?l 0] =>
      let T := constr:(P (Znth index l 0)) in
      point_pose T ltac:(apply H; lia)
  end;
  cbn [point_x point_y mk_point] in *; try lia; try tauto.
Ltac point_scan_goal :=
  match goal with
  | |- PointPartitionScanInv ?gp ?before ?cur ?lo ?hi ?pivot ?i ?j =>
      apply (proj2 (PointPartitionScanInv_index gp before cur lo hi pivot i j
        ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(try rewrite Zlength_point_swap_points; lia)))
  end.


Lemma proof_of_cmp_polar_values_return_wit_1 : cmp_polar_values_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2, point_x, point_y; simpl.
      assert (Heqy : a_y = b_y) by lia.
      assert (Heqx : a_x = b_x) by lia.
      subst b_y b_x.
      repeat right.
      repeat split; try reflexivity; try ring.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_2 : cmp_polar_values_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2, point_x, point_y; simpl.
      assert (Heqy : a_y = b_y) by lia.
      assert (Heqx : a_x = b_x) by lia.
      subst b_y b_x.
      repeat right.
      repeat split; try reflexivity; try ring.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_3 : cmp_polar_values_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2, point_x, point_y; simpl.
      assert (Heqy : a_y = b_y) by lia.
      assert (Heqx : a_x = b_x) by lia.
      subst b_y b_x.
      repeat right.
      repeat split; try reflexivity; try ring.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_4 : cmp_polar_values_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2, point_x, point_y; simpl.
      assert (Heqy : a_y = b_y) by lia.
      assert (Heqx : a_x = b_x) by lia.
      subst b_y b_x.
      repeat right.
      repeat split; try reflexivity; try ring.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_5 : cmp_polar_values_return_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      do 9 right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_pos_y gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_true_of_pos_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
      * unfold point_dist2. cbn. nia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_6 : cmp_polar_values_return_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      do 9 right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_pos_y gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_true_of_zero_y_nonneg_x gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
      * unfold point_dist2. cbn. nia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_7_split_goal_1 : cmp_polar_values_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.


  split_pures; try dump_pre_spatial; try lia; try nia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_7 : cmp_polar_values_return_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_values_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_8 : cmp_polar_values_return_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      do 8 right; left.
      cbn.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_pos_y gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_true_of_pos_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
      * unfold point_dist2. cbn. nia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_9 : cmp_polar_values_return_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pures; try dump_pre_spatial; auto; try lia; try nia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_10 : cmp_polar_values_return_wit_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      do 8 right; left.
      cbn.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
      * unfold point_dist2. cbn. lia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_11 : cmp_polar_values_return_wit_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_12 : cmp_polar_values_return_wit_12.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_13 : cmp_polar_values_return_wit_13.
Proof.
  (LLM_pre_process ltac:(int_auto));
     try
       (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
        simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_14 : cmp_polar_values_return_wit_14.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_15 : cmp_polar_values_return_wit_15.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_16 : cmp_polar_values_return_wit_16.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_17 : cmp_polar_values_return_wit_17.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_18 : cmp_polar_values_return_wit_18.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_19 : cmp_polar_values_return_wit_19.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_20 : cmp_polar_values_return_wit_20.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_21 : cmp_polar_values_return_wit_21.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_22 : cmp_polar_values_return_wit_22.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_23 : cmp_polar_values_return_wit_23.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_24 : cmp_polar_values_return_wit_24.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_25 : cmp_polar_values_return_wit_25.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_26 : cmp_polar_values_return_wit_26.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_27 : cmp_polar_values_return_wit_27.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_28 : cmp_polar_values_return_wit_28.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try
      (unfold PolarCmpResult, polar_upper_half, polar_cross, point_dist2 in *;
       simpl in *;
       split_pure_spatial;
       [ cancel
       | split_pures; try dump_pre_spatial; auto; try lia; try nia ]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_29 : cmp_polar_values_return_wit_29.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 2 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_30 : cmp_polar_values_return_wit_30.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 2 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_31 : cmp_polar_values_return_wit_31.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 2 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_32 : cmp_polar_values_return_wit_32.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 2 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_33 : cmp_polar_values_return_wit_33.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_34 : cmp_polar_values_return_wit_34.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_35 : cmp_polar_values_return_wit_35.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_36 : cmp_polar_values_return_wit_36.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_37 : cmp_polar_values_return_wit_37.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_38 : cmp_polar_values_return_wit_38.
Proof.
  (LLM_pre_process ltac:(int_auto));
    try (
      split_pure_spatial;
      [ cancel
      | repeat split_pures; try solve [dump_pre_spatial; lia];
        dump_pre_spatial;
        unfold PolarCmpResult;
      first
        [ do 3 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 5 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        | do 4 right; left; repeat split;
          unfold polar_upper_half, polar_cross, point_dist2; simpl; lia
        ]]).
Qed.

Lemma proof_of_cmp_polar_values_return_wit_39 : cmp_polar_values_return_wit_39.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      do 2 right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_pos_y gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_true_of_pos_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_40 : cmp_polar_values_return_wit_40.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      do 2 right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_zero_y_nonneg_x gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_true_of_pos_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_41 : cmp_polar_values_return_wit_41.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      do 2 right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_zero_y_neg_x gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_42 : cmp_polar_values_return_wit_42.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      do 2 right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy a_x a_y) by lia.
        rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy b_x b_y) by lia.
        reflexivity.
      * unfold polar_cross. cbn. lia.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_43 : cmp_polar_values_return_wit_43.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_zero_y_neg_x gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_true_of_pos_y gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_44 : cmp_polar_values_return_wit_44.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_true_of_pos_y gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_45 : cmp_polar_values_return_wit_45.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_zero_y_neg_x gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_true_of_zero_y_nonneg_x gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_46 : cmp_polar_values_return_wit_46.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      right; left.
      repeat split; try lia.
      * rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_true_of_zero_y_nonneg_x gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_47 : cmp_polar_values_return_wit_47.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_pos_y gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_false_of_zero_y_neg_x gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_48 : cmp_polar_values_return_wit_48.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_zero_y_nonneg_x gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_false_of_zero_y_neg_x gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_49 : cmp_polar_values_return_wit_49.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_pos_y gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy b_x b_y) by lia.
        reflexivity.
Qed.

Lemma proof_of_cmp_polar_values_return_wit_50 : cmp_polar_values_return_wit_50.
Proof.
  LLM_pre_process ltac:(int_auto).
  point_prepare.

  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      unfold PolarCmpResult.
      cbn.
      left.
      repeat split; try lia.
      * rewrite (polar_upper_half_true_of_zero_y_nonneg_x gx gy a_x a_y) by lia.
        reflexivity.
      * rewrite (polar_upper_half_false_of_nonpos_nonzero_y gx gy b_x b_y) by lia.
        reflexivity.
Qed.
