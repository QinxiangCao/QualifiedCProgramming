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


Require Import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_proof_manual2.

Include SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_proof_manual1.
Include SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_proof_manual2.
