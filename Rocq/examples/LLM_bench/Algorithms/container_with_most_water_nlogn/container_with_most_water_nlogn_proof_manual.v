From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn Require Import container_with_most_water_nlogn_goal.
Require Import AUXLib.MonotonicList.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib.
Local Open Scope sac.
Local Opaque IntArray.undef_full IntArray.undef_seg IntArray.full IntArray.seg.

Ltac nlogn_input_bounds :=
  match goal with Hlo : Forall (Z.le 0) ?l, Hhi : Forall (Z.ge 10000) ?l,
    Hlen : Zlength ?l = ?n |- _ =>
    assert (InputBounds : forall p, 0 <= p < n -> 0 <= Znth p l 0 <= 10000) by
      (intros p Hp;
       pose proof (proj1 (Forall_Znth _ 0 l) Hlo p ltac:(lia));
       pose proof (proj1 (Forall_Znth _ 0 l) Hhi p ltac:(lia)); lia)
  end.
Ltac nlogn_branch tac :=
  lazymatch goal with
  | |- _ |-- _ || _ =>
    first [solve [Left; nlogn_branch tac] | solve [Right; nlogn_branch tac]]
  | _ => solve [tac]
  end.

Ltac nlogn_local_branch tac :=
  lazymatch goal with
  | |- _ |-- _ || _ =>
    first [solve [Left; nlogn_local_branch tac] | solve [Right; nlogn_local_branch tac]]
  | |- _ |-- (@exp ?T ?Q) => fail
  | _ => solve [tac]
  end.

Ltac nlogn_cancel :=
  elim_emp; sepcon_right_assoc;
  repeat match goal with
  | |- ?P ** _ |-- _ => progress (cancel P)
  | |- ?P |-- ?P => cancel
  end; try cancel.


Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual2.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual3.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual4.

Include SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual1.
Include SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual2.
Include SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual3.
Include SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual4.
