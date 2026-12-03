From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_index_queue_goal.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_index_queue_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.
Require Import Algorithms.Dijkstra.Dijkstra.
From GraphLib Require Import Zweight.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_lib.
Import DijkstraGraph.
Import DijkstraLinkedForwardStar.
Import DijkstraIndexQueue.
Local Open Scope sac.

Lemma dijkstra_index_queue_sepcon_assoc2 :
  forall P Q R : Assertion,
    (P ** Q) ** R |-- P ** (Q ** R).
Proof.
  intros. sepcon_assoc_change. cancel.
Qed.

Lemma dijkstra_index_queue_undef_pair_merge :
  forall key data lo mid hi,
    lo <= mid <= hi ->
    IntArray.undef_seg key lo mid **
    IntArray.undef_seg data lo mid **
    IntArray.undef_seg key mid hi **
    IntArray.undef_seg data mid hi |--
    IntArray.undef_seg key lo hi **
    IntArray.undef_seg data lo hi.
Proof.
  intros key data lo mid hi Hrange.
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg key lo mid hi Hrange).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg data lo mid hi Hrange).
  cancel.
Qed.

Lemma dijkstra_index_queue_local_undef_full_to_zero_seg :
  forall p n,
    IntArray.undef_full p n |--
    IntArray.undef_seg (p + 0 * sizeof(INT)) 0 n.
Proof.
  intros p n.
  replace (p + 0 * sizeof(INT)) with p by lia.
  apply IntArray.undef_full_to_undef_seg.
Qed.

Lemma dijkstra_index_queue_heap_tail_zero_to_undef_pair :
  forall key data,
    heap_tail key 0 ** heap_tail data 0 |--
    IntArray.undef_seg key 0 heap_capacity **
    IntArray.undef_seg data 0 heap_capacity.
Proof.
  intros key data.
  apply derivable1_sepcon_mono.
  - apply (heap_tail_to_undef_seg key 0 ltac:(unfold heap_capacity; lia)).
  - apply (heap_tail_to_undef_seg data 0 ltac:(unfold heap_capacity; lia)).
Qed.

Lemma dijkstra_index_queue_undef_pair_to_heap_tail_zero :
  forall key data,
    IntArray.undef_seg key 0 heap_capacity **
    IntArray.undef_seg data 0 heap_capacity |--
    heap_tail key 0 ** heap_tail data 0.
Proof.
  intros key data.
  apply derivable1_sepcon_mono.
  - apply (undef_seg_to_heap_tail key 0 ltac:(unfold heap_capacity; lia)).
  - apply (undef_seg_to_heap_tail data 0 ltac:(unfold heap_capacity; lia)).
Qed.

Lemma dijkstra_index_queue_store_heap_zero_to_emp :
  forall key data queue_set,
    store_heap key data queue_set 0 |--
    “ mlist queue_set = nil ” &&
    IntArray.undef_seg key 0 heap_capacity **
    IntArray.undef_seg data 0 heap_capacity.
Proof.
  intros key data queue_set.
  unfold store_heap.
  Intros key_values.
  Intros data_values.
  match goal with
  | Hrep : heap_representation queue_set key_values data_values 0 |- _ =>
      destruct Hrep as (_ & _ & Hsize & Hkey_len & Hdata_len & _ & _);
      assert (Hempty : mlist queue_set = nil) by
        (unfold multiset_size in Hsize; apply Zlength_nil_inv; lia);
      assert (Hkey_nil : key_values = nil) by
        (apply Zlength_nil_inv; lia);
      assert (Hdata_nil : data_values = nil) by
        (apply Zlength_nil_inv; lia)
  end.
  subst key_values data_values.
  split_pure_spatial.
  - rewrite IntArray.full_empty.
    rewrite IntArray.full_empty.
    Intros.
    Intros.
    repeat rewrite sepcon_emp_equiv.
    Intros.
    apply dijkstra_index_queue_heap_tail_zero_to_undef_pair.
  - dump_pre_spatial; exact Hempty.
Qed.

Lemma dijkstra_index_queue_zero_seg_to_undef_full :
  forall p n,
    IntArray.undef_seg (p + 0 * sizeof(INT)) 0 n |--
    IntArray.undef_full p n.
Proof.
  intros p n.
  sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (p+0*sizeof(INT)) 0 n).
  replace (p + 0 * sizeof(INT) + 0 * sizeof(INT)) with p by lia.
  replace (n - 0) with n by lia.
  cancel.
Qed.

Lemma dijkstra_index_queue_zero_segs_to_undef_full_pair :
  forall key data n,
    IntArray.undef_seg (key + 0 * sizeof(INT)) 0 n **
    IntArray.undef_seg (data + 0 * sizeof(INT)) 0 n |--
    IntArray.undef_full key n **
    IntArray.undef_full data n.
Proof.
  intros key data n.
  sep_apply_l_atomic (dijkstra_index_queue_zero_seg_to_undef_full key n).
  sep_apply_l_atomic (dijkstra_index_queue_zero_seg_to_undef_full data n).
  cancel.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_init_entail_wit_1_split_goal_1 : dijkstra_linked_forward_star_init_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply dist_init_loop_start; auto.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_init_entail_wit_1 : dijkstra_linked_forward_star_init_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_init_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_init_entail_wit_2_split_goal_1 : dijkstra_linked_forward_star_init_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply dist_init_loop_step; auto.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_init_entail_wit_2 : dijkstra_linked_forward_star_init_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_init_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_init_return_wit_1_split_goal_1 : dijkstra_linked_forward_star_init_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace i with 10 in * by lia.
  apply dist_init_loop_to_dijkstra_init_dist; auto.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_init_return_wit_1 : dijkstra_linked_forward_star_init_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_init_return_wit_1_split_goal_1.
Qed.
