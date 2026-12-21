From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Export Dijkstra_linked_forward_star_decrease_key_c_program.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import Algorithms.Dijkstra.Dijkstra.
From GraphLib Require Import Zweight.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_lib.
Import DijkstraGraph.
Import DijkstraLinkedForwardStar.
Import DijkstraDecreaseKey.
Module Export ProgramPredicates := Dijkstra_linked_forward_star_decrease_key_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module dijkstra_linked_forward_star_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (head_values: (@list Z)),
ALL (to_values: (@list Z)),
ALL (weight_values: (@list Z)),
ALL (next_values: (@list Z)),
ALL (dist0: (@list Z)),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (vector_shape dist0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (visited_out: (Z -> Prop))  (dist_out: (@list Z)) ,
  “ ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_out)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (shortest_path_relaxation_bounded g source 1000000000 ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (dist_out: (@list Z)) ,
  “ (dijkstra_shortest_dist g source dist_out ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist_out )))
  F.
End WithCEnv.
End dijkstra_linked_forward_star_decrease_key.
Module dijkstra_linked_forward_star_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (dist0: (@list Z)),
HoareFun ([i32; i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), (_ as dist))) =>
  (“ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), (_ as dist))) (_ : unit) =>
  (EX (dist1: (@list Z)) ,
  “ (dijkstra_init_dist vertex_count source dist1 ) ”
  &&  (IntArray.full dist 10 dist1 )))
  F.
End WithCEnv.
End dijkstra_linked_forward_star_init.
Module pqdk_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_pop.default.
End WithCEnv.
End pqdk_pop.
Module pqdk_update_or_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_update_or_push.default.
End WithCEnv.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_decrease_key.default.
End WithCEnv.
End pqdk_decrease_key.
Module pqdk_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_push.default.
End WithCEnv.
End pqdk_push.
Module pqdk_sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_sift_down.default.
End WithCEnv.
End pqdk_sift_down.
Module pqdk_sift_up.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_sift_up.default.
End WithCEnv.
End pqdk_sift_up.
End Specs.

Module FnPtrSpec.
Module dijkstra_linked_forward_star_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dijkstra_linked_forward_star_decrease_key" ) ) Specs.dijkstra_linked_forward_star_decrease_key.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dijkstra_linked_forward_star_decrease_key" ) ) Specs.dijkstra_linked_forward_star_decrease_key.high_level_spec.
End WithCEnv.
End dijkstra_linked_forward_star_decrease_key.
Module dijkstra_linked_forward_star_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dijkstra_linked_forward_star_init" ) ) Specs.dijkstra_linked_forward_star_init.default.
End WithCEnv.
End dijkstra_linked_forward_star_init.
Module pqdk_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_pop.default.
End WithCEnv.
End pqdk_pop.
Module pqdk_update_or_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_update_or_push.default.
End WithCEnv.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_decrease_key.default.
End WithCEnv.
End pqdk_decrease_key.
Module pqdk_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_push.default.
End WithCEnv.
End pqdk_push.
Module pqdk_sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_sift_down.default.
End WithCEnv.
End pqdk_sift_down.
Module pqdk_sift_up.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program_spec.FnPtrSpec.pqdk_sift_up.default.
End WithCEnv.
End pqdk_sift_up.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition dijkstra_linked_forward_star_decrease_key_sig : FuncSig := ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

Definition dijkstra_linked_forward_star_decrease_key_low_level_spec : naive_C_Rules.Spec dijkstra_linked_forward_star_decrease_key_sig :=
  fun F =>
ALL (g: G),
ALL (head_values: (@list Z)),
ALL (to_values: (@list Z)),
ALL (weight_values: (@list Z)),
ALL (next_values: (@list Z)),
ALL (dist0: (@list Z)),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (vector_shape dist0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (visited_out: (Z -> Prop))  (dist_out: (@list Z)) ,
  “ ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_out)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out )))
  F.

Definition dijkstra_linked_forward_star_decrease_key_high_level_spec : naive_C_Rules.Spec dijkstra_linked_forward_star_decrease_key_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (shortest_path_relaxation_bounded g source 1000000000 ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (dist_out: (@list Z)) ,
  “ (dijkstra_shortest_dist g source dist_out ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist_out )))
  F.

End NamedFunctionSpecs.
