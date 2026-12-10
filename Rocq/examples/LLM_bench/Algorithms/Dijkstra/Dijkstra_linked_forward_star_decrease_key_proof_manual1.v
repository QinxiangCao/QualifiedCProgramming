From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Classical_Prop.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_decrease_key_goal.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_decrease_key_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import Algorithms.Dijkstra.Dijkstra.
From GraphLib Require Import Zweight.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_lib.
Import DijkstraGraph.
Import DijkstraLinkedForwardStar.
Import DijkstraDecreaseKey.
Local Open Scope sac.


Lemma dijkstra_dk_local_undef_full_to_zero_seg :
  forall p n,
    IntArray.undef_full p n |--
    IntArray.undef_seg (p + 0 * sizeof(INT)) 0 n.
Proof.
  intros p n.
  replace (p + 0 * sizeof(INT)) with p by lia.
  apply IntArray.undef_full_to_undef_seg.
Qed.

Lemma dijkstra_dk_zero_seg_to_undef_full :
  forall p n,
    IntArray.undef_seg (p + 0 * sizeof(INT)) 0 n |--
    IntArray.undef_full p n.
Proof.
  intros p n.
  rewrite (IntArray.undef_seg_to_undef_full (p + 0 * sizeof(INT)) 0 n).
  replace ((p + 0 * sizeof(INT)) + 0 * sizeof(INT)) with p by lia.
  replace (n - 0) with n by lia.
  cancel.
Qed.

Lemma dijkstra_dk_base_seg_to_undef_full :
  forall p n,
    IntArray.undef_seg p 0 n |--
    IntArray.undef_full p n.
Proof.
  intros p n.
  rewrite (IntArray.undef_seg_to_undef_full (p) 0 n).
  replace ((p) + 0 * sizeof(INT)) with p by lia.
  replace (n - 0) with n by lia.
  cancel.
Qed.

Lemma dijkstra_dk_queue_key_undef_seg_to_undef_full :
  IntArray.undef_seg ( &( "queue_key" ) ) 0 100000 |--
  IntArray.undef_full ( &( "queue_key" ) ) 100000.
Proof.
  apply dijkstra_dk_base_seg_to_undef_full.
Qed.

Lemma dijkstra_dk_queue_data_undef_seg_to_undef_full :
  IntArray.undef_seg ( &( "queue_data" ) ) 0 100000 |--
    IntArray.undef_full ( &( "queue_data" ) ) 100000.
Proof.
  apply dijkstra_dk_base_seg_to_undef_full.
Qed.

Lemma dijkstra_dk_heap_representation_empty :
  heap_representation
    partial_map_empty (@nil Z) (@nil Z) (repeat_Z (-1) 10) 10 0.
Proof.
  unfold heap_representation, heap_map_relation, heap_ordered,
    heap_pos_consistent, heap_data_valid, heap_data_unique,
    heap_pos_backlinks, heap_pos_forward_links.
  simpl.
  split; [unfold heap_capacity; lia |].
  split; [unfold heap_capacity; lia |].
  split.
  - split; [reflexivity |].
    split; [reflexivity |].
    split.
    + intros i j Hi Hj _; lia.
    + split.
      * intros index Hidx; lia.
      * intros data_x key_x Hpresent.
        unfold partial_map_present, partial_map_get,
          partial_map_empty in Hpresent.
        discriminate.
  - split.
    + intros child Hchild; lia.
    + split; [lia |].
      split.
      * unfold repeat_Z.
        rewrite Zlength_correct, repeat_length.
        simpl; lia.
      * split.
        -- intros index Hidx; lia.
        -- split.
           ++ intros index Hidx; lia.
           ++ intros data_x Hbound.
              left.
              unfold repeat_Z, absent.
              rewrite Znth_repeat.
              reflexivity.
Qed.

Lemma dijkstra_dk_store_heap_empty_from_arrays :
  forall key data pos,
    IntArray.undef_seg key 0 100000 **
    IntArray.undef_seg data 0 100000 **
    IntArray.full pos 10 (repeat_Z (-1) 10) |--
    store_heap key data pos 10 100000 partial_map_empty 0.
Proof.
  intros key data pos.
  unfold store_heap.
  Exists (@nil Z) (@nil Z) (repeat_Z (-1) 10).
  rewrite !IntArray.full_empty.
  split_pure_spatial.
  - cancel (IntArray.undef_seg key 0 100000).
    cancel (IntArray.undef_seg data 0 100000).
    cancel (IntArray.full pos 10 (repeat_Z (-1) 10)).
  - split_pures; dump_pre_spatial; auto.
    exact dijkstra_dk_heap_representation_empty.
Qed.

Lemma dijkstra_dk_store_heap_zero_to_undef_fulls :
  forall key data pos M,
    store_heap key data pos 10 100000 M 0 |--
    “ partial_map_is_empty M ” &&
    IntArray.undef_full key 100000 **
    IntArray.undef_full data 100000 **
    IntArray.undef_full pos 10.
Proof.
  intros key data pos M.
  unfold store_heap at 1.
  Intros key_values.
  Intros data_values.
  Intros pos_values.
  match goal with
  | Hrep : heap_representation
      M key_values data_values pos_values 10 0 |- _ =>
      pose proof Hrep as Hrep_keep
  end.
  destruct Hrep_keep as (_ & _ & Hmap & _ & _).
  destruct Hmap as (Hkey_len & Hdata_len & _ & _ & Hpresent_index).
  assert (Hkey_nil : key_values = nil)
    by (apply Zlength_nil_inv; lia).
  assert (Hdata_nil : data_values = nil)
    by (apply Zlength_nil_inv; lia).
  assert (Hempty : partial_map_is_empty M).
  {
    unfold partial_map_is_empty.
    intros data_x key_x Hpresent.
    specialize (Hpresent_index data_x key_x Hpresent)
      as [index [Hidx _]].
    lia.
  }
  subst key_values data_values.
  split_pure_spatial.
  - rewrite IntArray.full_empty.
    rewrite IntArray.full_empty.
    rewrite (dijkstra_dk_base_seg_to_undef_full key 100000).
    rewrite (dijkstra_dk_base_seg_to_undef_full data 100000).
    rewrite (IntArray.full_to_undef_full pos 10 pos_values).
    LLM_pre_process ltac:(lia || int_auto).
  - dump_pre_spatial; exact Hempty.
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
