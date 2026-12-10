From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Local Open Scope sac.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
From SimpleC.Verification Require Import int_ptr_array2_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import graph_matrix_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import graph_matrix_strategy_proof.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module prim_adjacency_matrix_return_matrix.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  *  * i32],  *  * i32)%ctype :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([i32;  *  * i32],  *  * i32)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G)  (result_matrix: (@list (@list Z))) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_matrix_matches result_matrix rg 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full retval n result_matrix )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  *  * i32],  *  * i32)%ctype :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
HoareFun ([i32;  *  * i32],  *  * i32)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G)  (result_matrix: (@list (@list Z))) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_matrix_matches result_matrix rg 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full retval n result_matrix )))
  F.
End prim_adjacency_matrix_return_matrix.
Module free_int_array.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32], void)%ctype
  (fun a =>
  ((IntArray.full a n l )))
  (fun a (_ : unit) =>
  (TT && emp ))
  F.
End free_int_array.
Module malloc.
Definition malloc_ptr : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ ((cap * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (size = (sizeof(PTR) * cap )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (PtrArray.undef_full retval cap )))
  F.
End malloc.
Module malloc_int_array.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  ((IntArray.undef_full retval n )))
  F.
End malloc_int_array.
End Specs.

Module FnPtrSpec.
Module prim_adjacency_matrix_return_matrix.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_adjacency_matrix_return_matrix" ) ) Specs.prim_adjacency_matrix_return_matrix.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_adjacency_matrix_return_matrix" ) ) Specs.prim_adjacency_matrix_return_matrix.high_level_spec.
End prim_adjacency_matrix_return_matrix.
Module free_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End free_int_array.
Module malloc.
Definition malloc_ptr : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_ptr.
End malloc.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
End FnPtrSpec.

(*----- Function prim_adjacency_matrix_return_matrix -----*)

Definition prim_adjacency_matrix_return_matrix_safety_wit_1 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000 )) (PreH6 : (PrimEnv g src )) (PreH7 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "visited" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_2 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_3 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_4 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_5 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  ((( &( "lowcost" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_6 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_7 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_8 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_9 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_10 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg vertex_parent i n )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_11 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg vertex_parent i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_12 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg vertex_parent 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg vertex_parent (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_13 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg vertex_parent 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg vertex_parent (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_14 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg vertex_parent i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_15 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg vertex_parent i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_16 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_17_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  “ False ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_18_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_19_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_20_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_21_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "min" ) )) # Int  |-> 1000000000)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_22_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_23_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_24_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> (Znth j l_lowcost 0))
  **  ((( &( "minIndex" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_25_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> (Znth j l_lowcost 0))
  **  ((( &( "minIndex" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_26_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> (Znth j l_lowcost 0))
  **  ((( &( "minIndex" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_27_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> (Znth j l_lowcost 0))
  **  ((( &( "minIndex" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_28_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH30 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_29_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH30 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_30_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_31_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_32_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_33_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_34_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_35_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_36_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = 0)) (PreH14 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH15 : (min = 0)) (PreH16 : (minIndex = 0)) (PreH17 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH19 : (l_edge_parent = (default_edge_list (n)))) (PreH20 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_37_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH16 : (growing_subgraph_state g s )) (PreH17 : (visited_matches_state g s l_visited )) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent )) (PreH20 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (minIndex <> (-1))) (PreH26 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_38_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 > minIndex)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= minIndex)) (PreH5 : (minIndex < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : (min = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ False ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_39_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 > minIndex)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= minIndex)) (PreH5 : (minIndex < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH26 : (minIndex <> (-1))) (PreH27 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH30 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ False ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_40_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex >= n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (minIndex <> (-1))) (PreH28 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ False ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_41_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex >= n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : (min = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ False ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_42_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : (min = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_43_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (minIndex <> (-1))) (PreH28 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_44_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 )),
  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost0 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_45_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : (minIndex = 0)) (PreH17 : (min = 0)) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH20 : (growing_subgraph_state g s_after )) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 )),
  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost0 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_46_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH40 : (0 <= j)) (PreH41 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_47_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH35 : (0 <= j)) (PreH36 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_48_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH2 : (w <> 1000000000)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH20 : (growing_subgraph_state g s )) (PreH21 : (visited_matches_state g s l_visited )) (PreH22 : ((state_vertex_count (s)) = i)) (PreH23 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH24 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH34 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_49_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH2 : (w <> 1000000000)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (i = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (min = 0)) (PreH19 : (s_after = (initSt (g) (src)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH21 : (growing_subgraph_state g s_after )) (PreH22 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH23 : ((state_vertex_count (s_after)) = 1)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH27 : (l_edge_parent0 = (default_edge_list (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH30 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_50_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_51_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_52_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_53_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_54_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_55_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_56_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_57_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_58_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_59_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_60_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_61_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> selected_row)
  **  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_62_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH41 : (0 <= j)) (PreH42 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_63_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH41 : (0 <= j)) (PreH42 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_64_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = 0)) (PreH20 : (minIndex = 0)) (PreH21 : (min = 0)) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH24 : (growing_subgraph_state g s_after )) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH29 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH36 : (0 <= j)) (PreH37 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_65_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = 0)) (PreH20 : (minIndex = 0)) (PreH21 : (min = 0)) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH24 : (growing_subgraph_state g s_after )) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH29 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH36 : (0 <= j)) (PreH37 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "selected_row" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_66_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "min" ) )) # Int  |-> 1000000000)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_67_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "min" ) )) # Int  |-> 1000000000)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_68_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_69_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_70_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_71_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_72_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_73_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_74_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_75_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_76_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_77_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_78_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s )) (PreH12 : (visited_matches_state g s l_visited_2 )) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH20 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (src = 0)) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000 )) (PreH32 : (PrimEnv g src )) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after l_visited )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (PtrArray.undef_full retval n )
  **  ((( &( "mst" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_79_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s )) (PreH12 : (visited_matches_state g s l_visited_2 )) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH20 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (i = 0)) (PreH26 : (minIndex = 0)) (PreH27 : (src = 0)) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000 )) (PreH32 : (PrimEnv g src )) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after l_visited )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (PtrArray.undef_full retval n )
  **  ((( &( "mst" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_80_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "j" ) )) # Int  |->_)
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> retval)
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (IntArray.undef_full retval n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_81_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (IntArray.undef_seg row_ptr j n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_82_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg row_ptr 0 (j + 1 ) ((@app Z) (row_prefix) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg row_ptr (j + 1 ) n )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_83_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg row_ptr 0 (j + 1 ) ((@app Z) (row_prefix) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg row_ptr (j + 1 ) n )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_84_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (IntArray.undef_seg row_ptr j n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_85_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (IntArray.undef_seg row_ptr j n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_86_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (PtrArray.undef_seg mst i n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_87_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  ((( &( "p" ) )) # Int  |-> (Znth i l_vertex_parent 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n result_matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_88_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1 ) )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_89_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1 ) )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_90_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 > (Znth i l_vertex_parent 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s_after )) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after )) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH17 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n result_matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_91_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 > (Znth i l_vertex_parent 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s_after )) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after )) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH17 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n result_matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_92_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth i l_vertex_parent 0) >= n)) (PreH2 : (0 <= (Znth i l_vertex_parent 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n result_matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_return_matrix_safety_wit_93_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth i l_vertex_parent 0) >= n)) (PreH2 : (0 <= (Znth i l_vertex_parent 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "mst" ) )) # Ptr  |-> mst)
  **  (IntPtrArray2.full mst n result_matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "vertex_parent" ) )) # Ptr  |-> vertex_parent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_1 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000 )) (PreH6 : (PrimEnv g src )) (PreH7 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg retval 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg retval 0 n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000 )) (PreH6 : (PrimEnv g src )) (PreH7 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_1_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000 )) (PreH6 : (PrimEnv g src )) (PreH7 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_2 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg visited 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_2_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_3 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg retval 0 0 ((@repeat_Z Z) (1000000000) (0)) )
  **  (IntArray.undef_seg retval 0 n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (i)) = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (((@repeat_Z Z) (1000000000) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (0) (i)) = ((@repeat_Z Z) (0) (n)))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_2 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (1000000000) (0)) = (@nil Z))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_4 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@repeat_Z Z) (1000000000) ((i + 1 ))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((i + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_4_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((i + 1 ))))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_5 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.seg retval 0 0 ((@repeat_Z Z) ((-1)) (0)) )
  **  (IntArray.undef_seg retval 0 n )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (1000000000) (i)) = ((@repeat_Z Z) (1000000000) (n))) ”
  &&  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (1000000000) (i)) = ((@repeat_Z Z) (1000000000) (n)))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_2 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) ((-1)) (0)) = (@nil Z))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_6 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg vertex_parent 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg vertex_parent (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.seg vertex_parent 0 (i + 1 ) ((@repeat_Z Z) ((-1)) ((i + 1 ))) )
  **  (IntArray.undef_seg vertex_parent (i + 1 ) n )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_6_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 ))))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_7_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  “ (0 = 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) ((-1)) (i)) = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_7_boot_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) ((-1)) (i)) = ((@repeat_Z Z) ((-1)) (n)))
.

Definition prim_adjacency_matrix_return_matrix_entail_wit_8_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full vertex_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  EX (l_visited: (@list Z))  (l_lowcost: (@list Z))  (l_vertex_parent: (@list Z))  (l_edge_parent: (@list E))  (s: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ ((0 = 0) -> ((1000000000 = 1000000000) /\ ((-1) = (-1)))) ”
  &&  “ ((1 <= 0) -> ((1000000000 = 0) /\ ((-1) = 0))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (l_edge_parent = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z) (i_2: Z)  (PreH1 : (i_2 < n)) (PreH2 : (i_2 = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (i >= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  EX (s: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ ((0 = 0) -> ((1000000000 = 1000000000) /\ ((-1) = (-1)))) ”
  &&  “ ((1 <= 0) -> ((1000000000 = 0) /\ ((-1) = 0))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= (Znth j l_lowcost 0)) ”
  &&  “ ((Znth j l_lowcost 0) <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (((j + 1 ) = 0) -> (((Znth j l_lowcost 0) = 1000000000) /\ (j = (-1)))) ”
  &&  “ ((1 <= (j + 1 )) -> (((Znth j l_lowcost 0) = 0) /\ (j = 0))) ”
  &&  “ ((j <> (-1)) -> ((0 <= j) /\ (j < (j + 1 )))) ”
  &&  “ (l_lowcost_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (l_edge_parent_2 = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent_2 = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  TT && emp 
|--
  EX (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (INT_MIN <= (Znth j ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) 0)) ”
  &&  “ ((Znth j ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) 0) <= INT_MAX) ”
  &&  “ (((j + 1 ) = 0) -> (((Znth j ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) 0) = 1000000000) /\ (j = (-1)))) ”
  &&  “ ((1 <= (j + 1 )) -> (((Znth j ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) 0) = 0) /\ (j = 0))) ”
  &&  “ ((j <> (-1)) -> ((0 <= j) /\ (j < (j + 1 )))) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= (Znth j l_lowcost 0)) ”
  &&  “ ((Znth j l_lowcost 0) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s_2 (j + 1 ) 1000000000 j l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ ((j = (-1)) -> ((Znth j l_lowcost 0) = 1000000000)) ”
  &&  “ ((j <> (-1)) -> ((Znth j l_lowcost 0) = ((@Znth Z) (j) (l_lowcost_2) (0)))) ”
  &&  “ ((j <> (-1)) -> ((0 <= j) /\ (j < (j + 1 )))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (INT_MIN <= (Znth j l_lowcost 0)) ”
  &&  “ ((Znth j l_lowcost 0) <= INT_MAX) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s (j + 1 ) 1000000000 j l_lowcost l_edge_parent_2 ) ”
  &&  “ ((j = (-1)) -> ((Znth j l_lowcost 0) = 1000000000)) ”
  &&  “ ((j <> (-1)) -> ((Znth j l_lowcost 0) = ((@Znth Z) (j) (l_lowcost) (0)))) ”
  &&  “ ((j <> (-1)) -> ((0 <= j) /\ (j < (j + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH30 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s_2 (j + 1 ) 1000000000 minIndex l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ ((minIndex = (-1)) -> (min = 1000000000)) ”
  &&  “ ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost_2) (0)))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH30 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s (j + 1 ) 1000000000 minIndex l_lowcost l_edge_parent_2 ) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (((j + 1 ) = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= (j + 1 )) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  “ (l_lowcost_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (l_edge_parent_2 = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent_2 = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  TT && emp 
|--
  EX (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((j + 1 ) = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= (j + 1 )) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (((j + 1 ) = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= (j + 1 )) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  “ (l_lowcost_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (l_edge_parent_2 = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent_2 = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  TT && emp 
|--
  EX (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((j + 1 ) = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= (j + 1 )) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((i < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s_2 (j + 1 ) 1000000000 minIndex l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ ((minIndex = (-1)) -> (min = 1000000000)) ”
  &&  “ ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost_2) (0)))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s (j + 1 ) 1000000000 minIndex l_lowcost l_edge_parent_2 ) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (min = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (l_lowcost_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (l_edge_parent_2 = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent_2 = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  TT && emp 
|--
  EX (s_2: St) ,
  “ (j = n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (min = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St)  (u: Z)  (v: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (candidate_vertex_exists_in_range n g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (minIndex <> (-1)) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost_2) (0))) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent_2 minIndex u v ) ”
  &&  “ (min_vertex_in_range g s_2 n 1000000000 minIndex l_lowcost_2 l_edge_parent_2 ) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St)  (u: Z)  (v: Z) ,
  “ (j = n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (minIndex <> (-1)) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost) (0))) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent_2 minIndex u v ) ”
  &&  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2 ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : (min = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0: (@list E))  (s_2: St)  (s_after: St)  (row_ptr: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost0 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0 ) ”
  &&  “ (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0 = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent_2 = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent0 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost0 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH2 : (minIndex < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : (min = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth minIndex matrix inhabitant))) (Znth minIndex matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
|--
  EX (s_2: St) ,
  “ (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (((@replace_Znth Z) (minIndex) (1) (l_visited)) = ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (src)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (vertex_parent_matches_edge_parent g src ((@repeat_Z Z) ((-1)) (n)) (default_edge_list (n)) ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (minIndex <> (-1))) (PreH28 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0: (@list E))  (s_2: St)  (s_after: St)  (u_2: Z)  (v_2: Z)  (row_ptr: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0 l_edge_parent0 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost0 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after l_edge_parent0 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent0 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost0 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent0 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost0 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH2 : (minIndex < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH28 : (minIndex <> (-1))) (PreH29 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH30 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH31 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH32 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth minIndex matrix inhabitant))) (Znth minIndex matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
|--
  EX (l_visited_2: (@list Z))  (l_edge_parent0: (@list E))  (s_2: St)  (s_after: St)  (u_2: Z)  (v_2: Z) ,
  “ (((@replace_Znth Z) (minIndex) (1) (l_visited)) = ((@replace_Znth Z) (minIndex) (1) (l_visited_2))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent0 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after l_edge_parent0 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent0 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 )),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost0 )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex 0 l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 )),
  TT && emp 
|--
  EX (l_edge_parent0_2: (@list E))  (l_edge_parent: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex 0 l_lowcost0 l_edge_parent0_2 l_lowcost0 l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : (minIndex = 0)) (PreH17 : (min = 0)) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH20 : (growing_subgraph_state g s_after )) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 )),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost0 )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent: (@list E))  (s_2: St)  (s_after_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after_2 = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (l_lowcost0_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0_2 = (default_edge_list (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex 0 l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : (minIndex = 0)) (PreH17 : (min = 0)) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH20 : (growing_subgraph_state g s_after )) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent0 )),
  TT && emp 
|--
  EX (l_edge_parent: (@list E))  (s_2: St) ,
  “ (((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (n)))) = ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (0)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (0)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (0)) ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (0)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (0)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (0)) 0 0 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) (default_edge_list (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 ((@repeat_Z Z) ((-1)) (n)) l_edge_parent ) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (0)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH41 : (0 <= j)) (PreH42 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0))) ”
  &&  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited_2))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost_2 )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost_2) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent_2 )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent_2) ((-1))))
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH41 : (0 <= j)) (PreH42 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  TT && emp 
|--
  EX (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (((@Znth Z) (j) (l_vertex_parent) ((-1))) = (Znth j l_vertex_parent 0)) ”
  &&  “ (((@Znth Z) (j) (l_lowcost) (0)) = (Znth j l_lowcost 0)) ”
  &&  “ (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = (Znth j ((@replace_Znth Z) (minIndex) (1) (l_visited)) 0)) ”
  &&  “ (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) = (Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0)) ”
  &&  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0 l_edge_parent0_2 l_lowcost l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = 0)) (PreH20 : (minIndex = 0)) (PreH21 : (min = 0)) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH24 : (growing_subgraph_state g s_after )) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH29 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH36 : (0 <= j)) (PreH37 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0))) ”
  &&  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after_2 = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (l_lowcost0_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0_2 = (default_edge_list (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex j l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited_2))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost_2 )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost_2) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent_2 )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent_2) ((-1))))
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = 0)) (PreH20 : (minIndex = 0)) (PreH21 : (min = 0)) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH24 : (growing_subgraph_state g s_after )) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH29 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH36 : (0 <= j)) (PreH37 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
|--
  EX (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (((@Znth Z) (j) (l_vertex_parent_2) ((-1))) = (Znth j l_vertex_parent 0)) ”
  &&  “ (((@Znth Z) (j) (l_lowcost_2) (0)) = (Znth j l_lowcost 0)) ”
  &&  “ (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n))))) (0)) = (Znth j ((@replace_Znth Z) (minIndex) (1) (l_visited)) 0)) ”
  &&  “ (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) = (Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0)) ”
  &&  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0))) ”
  &&  “ ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (src)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex j ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.missing_i lowcost j 0 n l_lowcost_2 )
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after_2 = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (l_lowcost0_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0_2 = (default_edge_list (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH5 : (minIndex >= INT_MIN)) (PreH6 : (w >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH8 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH9 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH10 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH11 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH12 : (w <> 1000000000)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH20 : (src = 0)) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000 )) (PreH25 : (PrimEnv g src )) (PreH26 : (i = 0)) (PreH27 : (minIndex = 0)) (PreH28 : (min = 0)) (PreH29 : (s_after = (initSt (g) (src)))) (PreH30 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = 1)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH37 : (l_edge_parent0 = (default_edge_list (n)))) (PreH38 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH39 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH40 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  EX (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (src)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1 ) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH5 : (minIndex >= INT_MIN)) (PreH6 : (w >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH8 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH9 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH10 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH11 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH12 : (w <> 1000000000)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH20 : (src = 0)) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000 )) (PreH25 : (PrimEnv g src )) (PreH26 : (1 <= i)) (PreH27 : (i < n)) (PreH28 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH29 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH30 : (growing_subgraph_state g s )) (PreH31 : (visited_matches_state g s l_visited )) (PreH32 : ((state_vertex_count (s)) = i)) (PreH33 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH34 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH35 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH36 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH37 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH38 : (growing_subgraph_state g s_after )) (PreH39 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH40 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH41 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH44 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH45 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH46 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH47 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> minIndex)
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after_2 = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (l_lowcost0_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0_2 = (default_edge_list (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH5 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH8 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH9 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH10 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH11 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH12 : (w <> 1000000000)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH20 : (src = 0)) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000 )) (PreH25 : (PrimEnv g src )) (PreH26 : (i = 0)) (PreH27 : (minIndex = 0)) (PreH28 : (min = 0)) (PreH29 : (s_after = (initSt (g) (src)))) (PreH30 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = 1)) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH37 : (l_edge_parent0 = (default_edge_list (n)))) (PreH38 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH39 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH40 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (src)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1 ) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH16 : (prim_input_weight_bound n 1000000000 )) (PreH17 : (PrimEnv g src )) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH5 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH8 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH9 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH10 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH11 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH12 : (w <> 1000000000)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH20 : (src = 0)) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH24 : (prim_input_weight_bound n 1000000000 )) (PreH25 : (PrimEnv g src )) (PreH26 : (1 <= i)) (PreH27 : (i < n)) (PreH28 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH29 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH30 : (growing_subgraph_state g s )) (PreH31 : (visited_matches_state g s l_visited )) (PreH32 : ((state_vertex_count (s)) = i)) (PreH33 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH34 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH35 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH36 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH37 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH38 : (growing_subgraph_state g s_after )) (PreH39 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH40 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH41 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH44 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH45 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH46 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH47 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH5 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH8 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH9 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH10 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH11 : (w <> 1000000000)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= minIndex)) (PreH17 : (minIndex < n)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH19 : (src = 0)) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH23 : (prim_input_weight_bound n 1000000000 )) (PreH24 : (PrimEnv g src )) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH28 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH29 : (growing_subgraph_state g s )) (PreH30 : (visited_matches_state g s l_visited )) (PreH31 : ((state_vertex_count (s)) = i)) (PreH32 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH33 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH34 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH35 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH36 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH37 : (growing_subgraph_state g s_after )) (PreH38 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH39 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH40 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH43 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH44 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH45 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH46 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after_2 = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (l_lowcost0_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0_2 = (default_edge_list (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH5 : (((@Znth Z) (j) (l_vertex_parent) ((-1))) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH8 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH9 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH10 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH11 : (w <> 1000000000)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= minIndex)) (PreH17 : (minIndex < n)) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH19 : (src = 0)) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH23 : (prim_input_weight_bound n 1000000000 )) (PreH24 : (PrimEnv g src )) (PreH25 : (i = 0)) (PreH26 : (minIndex = 0)) (PreH27 : (min = 0)) (PreH28 : (s_after = (initSt (g) (src)))) (PreH29 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = 1)) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH36 : (l_edge_parent0 = (default_edge_list (n)))) (PreH37 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH38 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
  **  (IntArray.missing_i vertex_parent j 0 n l_vertex_parent )
  **  (((vertex_parent + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_vertex_parent) ((-1))))
|--
  EX (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (src)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (src)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (src)) ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (src)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (src)) minIndex (j + 1 ) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) (default_edge_list (n)) l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH41 : (0 <= j)) (PreH42 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = i) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost0_2 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s_2 l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s_2 s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (1 <= i)) (PreH20 : (i < n)) (PreH21 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = i)) (PreH26 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH27 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH30 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH37 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH41 : (0 <= j)) (PreH42 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  TT && emp 
|--
  EX (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) ((state_vertex_count (s)))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent0_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0_2 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0_2 minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent0_2 minIndex u_2 v_2 ) ”
  &&  “ (selected_parent_add_to_mst g s s_after_2 l_edge_parent0_2 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = ((state_vertex_count (s)) + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent0_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0 l_edge_parent0_2 l_lowcost l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = 0)) (PreH20 : (minIndex = 0)) (PreH21 : (min = 0)) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH24 : (growing_subgraph_state g s_after )) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH29 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH36 : (0 <= j)) (PreH37 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after_2 = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0_2 ) ”
  &&  “ (l_lowcost0_2 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0_2 = (default_edge_list (n))) ”
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after_2 minIndex (j + 1 ) l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (INT_MIN <= min)) (PreH18 : (min <= INT_MAX)) (PreH19 : (i = 0)) (PreH20 : (minIndex = 0)) (PreH21 : (min = 0)) (PreH22 : (s_after = (initSt (g) (src)))) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH24 : (growing_subgraph_state g s_after )) (PreH25 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH26 : ((state_vertex_count (s_after)) = 1)) (PreH27 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH28 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH29 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH30 : (l_edge_parent0 = (default_edge_list (n)))) (PreH31 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH32 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH33 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH36 : (0 <= j)) (PreH37 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (n)))) = ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))))))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))) ”
  &&  “ ((@safeExec St unit) (prim_state_is ((initSt (g) (0)))) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g (initSt (g) (0)) ) ”
  &&  “ (visited_matches_state g (initSt (g) (0)) ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) ) ”
  &&  “ ((state_vertex_count ((initSt (g) (0)))) = 1) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (0)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) ) ”
  &&  “ (lowcost_values_in_range 1000000000 ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 (initSt (g) (0)) 0 (j + 1 ) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))))) (default_edge_list (((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z))))))) l_lowcost l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_sum_matches_state (initSt (g) (0)) l_lowcost ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH40 : (0 <= j)) (PreH41 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i = 0) -> (min = 0)) ”
  &&  “ (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0)))) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH40 : (0 <= j)) (PreH41 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (((@replace_Znth Z) (minIndex) (1) (l_visited)) = ((@replace_Znth Z) (minIndex) (1) (l_visited_2))) ”
  &&  “ (j = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i = 0) -> (min = 0)) ”
  &&  “ (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0)))) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH35 : (0 <= j)) (PreH36 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ ((i = 0) -> (min = 0)) ”
  &&  “ (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0)))) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH35 : (0 <= j)) (PreH36 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (((@replace_Znth Z) (minIndex) (1) (l_visited)) = ((@replace_Znth Z) (minIndex) (1) (l_visited_2))) ”
  &&  “ (j = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ ((i = 0) -> (min = 0)) ”
  &&  “ (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0_2) (0)))) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : ((i = 0) -> (min = 0))) (PreH14 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after )) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH19 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (1 <= i)) (PreH12 : (i < n)) (PreH13 : ((i = 0) -> (min = 0))) (PreH14 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after )) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH19 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (i = 0)) (PreH12 : (minIndex = 0)) (PreH13 : ((i = 0) -> (min = 0))) (PreH14 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after )) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH19 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (i = 0)) (PreH12 : (minIndex = 0)) (PreH13 : ((i = 0) -> (min = 0))) (PreH14 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (growing_subgraph_state g s_after )) (PreH18 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH19 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH20 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH23 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (0) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (0 + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_17_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  EX (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_vertex_parent_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i_2 - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_3 ) ”
  &&  “ ((state_vertex_count (s_2)) = i_2) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_3 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_3 ) ”
  &&  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000 )) ”
  &&  “ (min_vertex_in_range g s_2 0 1000000000 (-1) l_lowcost_3 l_edge_parent_3 ) ”
  &&  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ”
  &&  “ (((-1) <> (-1)) -> (1000000000 = ((@Znth Z) ((-1)) (l_lowcost_3) (0)))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_3 )
  **  (IntArray.full lowcost n l_lowcost_3 )
  **  (IntArray.full vertex_parent n l_vertex_parent_3 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  TT && emp 
|--
  EX (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (state_vertex_count (s))) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent_2 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000 )) ”
  &&  “ (min_vertex_in_range g s 0 1000000000 (-1) l_lowcost_2 l_edge_parent_3 ) ”
  &&  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ”
  &&  “ (((-1) <> (-1)) -> (1000000000 = ((@Znth Z) ((-1)) (l_lowcost_2) (0)))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_17_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  EX (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_vertex_parent_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) (Prim2_loop (g) ((i_2 - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_3 ) ”
  &&  “ ((state_vertex_count (s_2)) = i_2) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_3 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_3 ) ”
  &&  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s_2 l_lowcost_3 l_edge_parent_3 1000000000 )) ”
  &&  “ (min_vertex_in_range g s_2 0 1000000000 (-1) l_lowcost_3 l_edge_parent_3 ) ”
  &&  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ”
  &&  “ (((-1) <> (-1)) -> (1000000000 = ((@Znth Z) ((-1)) (l_lowcost_3) (0)))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_3 )
  **  (IntArray.full lowcost n l_lowcost_3 )
  **  (IntArray.full vertex_parent n l_vertex_parent_3 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  TT && emp 
|--
  EX (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (state_vertex_count (s))) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent_2 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000 )) ”
  &&  “ (min_vertex_in_range g s 0 1000000000 (-1) l_lowcost_2 l_edge_parent_3 ) ”
  &&  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ”
  &&  “ (((-1) <> (-1)) -> (1000000000 = ((@Znth Z) ((-1)) (l_lowcost_2) (0)))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_18_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited_2 ) ”
  &&  “ ((state_vertex_count (s)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (((i + 1 ) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1 ) - 1 ))) X ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after l_visited ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (((i + 1 ) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1 ) - 1 ))) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_18_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited_2 ) ”
  &&  “ ((state_vertex_count (s)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (((i + 1 ) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1 ) - 1 ))) X ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after l_visited ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (growing_subgraph_state g s_after )) (PreH16 : (visited_matches_state g s_after l_visited )) (PreH17 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH18 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH19 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH20 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = (0 + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (((0 + 1 ) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((0 + 1 ) - 1 ))) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_19_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s )) (PreH12 : (visited_matches_state g s l_visited_2 )) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH20 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (src = 0)) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000 )) (PreH32 : (PrimEnv g src )) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after l_visited )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (PtrArray.undef_full retval n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  EX (result_matrix: (@list (@list Z)))  (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_vertex_parent_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_after_2: St)  (rg: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3 ) ”
  &&  “ (result_matrix = (inf_matrix (0) (n) (1000000000))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (PtrArray.undef_seg retval 0 n )
  **  (IntPtrArray2.full retval 0 result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_3 )
  **  (IntArray.full lowcost n l_lowcost_3 )
  **  (IntArray.full vertex_parent n l_vertex_parent_3 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s )) (PreH12 : (visited_matches_state g s l_visited_2 )) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH20 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (1 <= i)) (PreH26 : (i < n)) (PreH27 : (src = 0)) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000 )) (PreH32 : (PrimEnv g src )) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after l_visited )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_edge_parent_3: (@list E))  (s_after_2: St)  (rg: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_3 ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.full retval 0 (inf_matrix (0) (n) (1000000000)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_19_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s )) (PreH12 : (visited_matches_state g s l_visited_2 )) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH20 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (i = 0)) (PreH26 : (minIndex = 0)) (PreH27 : (src = 0)) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000 )) (PreH32 : (PrimEnv g src )) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after l_visited )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (PtrArray.undef_full retval n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  EX (result_matrix: (@list (@list Z)))  (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_vertex_parent_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_after_2: St)  (rg: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_3 l_edge_parent_3 ) ”
  &&  “ (result_matrix = (inf_matrix (0) (n) (1000000000))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (PtrArray.undef_seg retval 0 n )
  **  (IntPtrArray2.full retval 0 result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_3 )
  **  (IntArray.full lowcost n l_lowcost_3 )
  **  (IntArray.full vertex_parent n l_vertex_parent_3 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i_2 >= n)) (PreH3 : (1 <= i_2)) (PreH4 : (i_2 <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s )) (PreH12 : (visited_matches_state g s l_visited_2 )) (PreH13 : ((state_vertex_count (s)) = i_2)) (PreH14 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH16 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH17 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH19 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH20 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= minIndex)) (PreH24 : (minIndex < n)) (PreH25 : (i = 0)) (PreH26 : (minIndex = 0)) (PreH27 : (src = 0)) (PreH28 : (2 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH31 : (prim_input_weight_bound n 1000000000 )) (PreH32 : (PrimEnv g src )) (PreH33 : (INT_MIN <= min)) (PreH34 : (min <= INT_MAX)) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after l_visited )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH39 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH40 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_edge_parent_3: (@list E))  (s_after_2: St)  (rg: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_3 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_3 ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.full retval 0 (inf_matrix (0) (n) (1000000000)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_20_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (((mst + (i * sizeof(PTR)))) # Ptr  |-> retval)
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (IntArray.undef_full retval n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (row_ptr: Z)  (row_prefix: (@list Z))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_2 = (inf_matrix (i) (n) (1000000000))) ”
  &&  “ (row_prefix = ((@repeat_Z Z) (1000000000) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.full mst i result_matrix_2 )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 0 row_prefix )
  **  (IntArray.undef_seg row_ptr 0 n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= (state_vertex_count (s_after))) ”
  &&  “ (prim_state_graph_matches rg_2 s_after ) ”
  &&  “ (selected_edges_match_state g 0 s_after l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ ((@nil Z) = ((@repeat_Z Z) (1000000000) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_21_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg row_ptr 0 (j + 1 ) ((@app Z) (row_prefix) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg row_ptr (j + 1 ) n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (row_ptr_2: Z)  (row_prefix_2: (@list Z))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_2 = (inf_matrix (i) (n) (1000000000))) ”
  &&  “ (row_prefix_2 = ((@repeat_Z Z) (1000000000) ((j + 1 )))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.full mst i result_matrix_2 )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.seg row_ptr_2 0 (j + 1 ) row_prefix_2 )
  **  (IntArray.undef_seg row_ptr_2 (j + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (result_matrix: (@list (@list Z))) (row_prefix: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (((@app Z) (((@repeat_Z Z) (1000000000) (j))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((j + 1 )))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (state_vertex_count (s_after))) ”
  &&  “ (prim_state_graph_matches rg_2 s_after ) ”
  &&  “ (selected_edges_match_state g 0 s_after l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_22_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (IntArray.undef_seg row_ptr j n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_2 = (inf_matrix ((i + 1 )) (n) (1000000000))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (IntPtrArray2.full mst (i + 1 ) result_matrix_2 )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntPtrArray2.full mst i result_matrix )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.full mst (i + 1 ) (inf_matrix ((i + 1 )) (n) (1000000000)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_23_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (PtrArray.undef_seg mst i n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 0 ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent l_edge_parent_2 1000000000 0 ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix_2 )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_24_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i l_vertex_parent 0) < n)) (PreH2 : (0 <= (Znth i l_vertex_parent 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G)  (row_ptr: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (Znth i l_vertex_parent 0)) ”
  &&  “ ((Znth i l_vertex_parent 0) < n) ”
  &&  “ ((Znth i l_vertex_parent 0) = (Znth i l_vertex_parent_2 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i ) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.missing_i graph n (Znth i l_vertex_parent 0) row_ptr matrix )
  **  (((graph + ((Znth i l_vertex_parent 0) * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (Znth i l_vertex_parent 0) matrix inhabitant) )
  **  (IntPtrArray2.full mst n result_matrix_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH2 : ((Znth i l_vertex_parent 0) < n)) (PreH3 : (0 <= (Znth i l_vertex_parent 0))) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth (Znth i l_vertex_parent 0) matrix inhabitant))) (Znth (Znth i l_vertex_parent 0) matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n (Znth i l_vertex_parent 0) row_ptr matrix )
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (Znth i l_vertex_parent 0)) ”
  &&  “ ((Znth i l_vertex_parent 0) < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent_2 1000000000 i ) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntPtrArray2.missing_i graph n (Znth i l_vertex_parent 0) row_ptr matrix )
  **  (IntArray.full row_ptr n (Znth (Znth i l_vertex_parent 0) matrix inhabitant) )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_25_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (row_ptr: Z) (i: Z) (p: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (p = (Znth i l_vertex_parent 0))) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full row_ptr n (Znth p matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n p row_ptr matrix )
  **  (((graph + (p * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G)  (mst_row: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ ((Znth i (Znth p matrix inhabitant) 0) = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent_2 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n p mst_row result_matrix_2 )
  **  (((mst + (p * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full mst_row n (Znth p result_matrix_2 inhabitant) )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (row_ptr: Z) (i: Z) (p: Z) (mst: Z) (row_ptr_2: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (p = (Znth i l_vertex_parent 0))) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full row_ptr_2 ((@Zlength Z) ((Znth p result_matrix inhabitant))) (Znth p result_matrix inhabitant) )
  **  (IntPtrArray2.missing_i mst n p row_ptr_2 result_matrix )
  **  (IntArray.full row_ptr n (Znth p matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n p row_ptr matrix )
  **  (((graph + (p * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (p = (Znth i l_vertex_parent 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent l_edge_parent_2 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n p row_ptr_2 result_matrix_2 )
  **  (IntArray.full row_ptr_2 n (Znth p result_matrix_2 inhabitant) )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_26_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (mst_row: Z) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full mst_row n ((@replace_Znth Z) (i) (w) ((Znth p result_matrix inhabitant))) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n p mst_row result_matrix )
  **  (((mst + (p * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G)  (mst_row_2: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (w = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent_2 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n i mst_row_2 (set_matrix_entry (result_matrix_2) (p) (i) (w)) )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> mst_row_2)
  **  (IntArray.full mst_row_2 n (Znth i (set_matrix_entry (result_matrix_2) (p) (i) (w)) inhabitant) )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (mst_row: Z) (i: Z) (p: Z) (w: Z) (mst: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full mst_row n ((@replace_Znth Z) (i) (w) ((Znth p result_matrix inhabitant))) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n p mst_row result_matrix )
  **  (((mst + (p * sizeof(PTR)))) # Ptr  |-> mst_row)
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G)  (mst_row_2: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (w = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent l_edge_parent_2 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n i mst_row_2 (set_matrix_entry (result_matrix_2) (p) (i) (w)) )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> mst_row_2)
  **  (IntArray.full mst_row_2 n (Znth i (set_matrix_entry (result_matrix_2) (p) (i) (w)) inhabitant) )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_27_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (mst_row: Z) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full mst_row n ((@replace_Znth Z) (p) (w) ((Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) inhabitant))) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)) )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (w = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent_2 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (mst_row: Z) (i: Z) (p: Z) (w: Z) (mst: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full mst_row n ((@replace_Znth Z) (p) (w) ((Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) inhabitant))) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)) )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> mst_row)
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (w = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) l_vertex_parent l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix_2) (p) (i) (w)) )
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_28_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1 ) )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (p: Z) (w: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix (set_undirected_matrix_entry (result_matrix) (p) (i) (w)) l_vertex_parent l_edge_parent 1000000000 (i + 1 ) )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (state_vertex_count (s_after))) ”
  &&  “ (prim_state_graph_matches rg_2 s_after ) ”
  &&  “ (selected_edges_match_state g 0 s_after l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g 0 matrix (set_undirected_matrix_entry (result_matrix) ((Znth i l_vertex_parent 0)) (i) ((Znth i (Znth (Znth i l_vertex_parent 0) matrix inhabitant) 0))) l_vertex_parent l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_28_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (0 > (Znth i l_vertex_parent 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s_after )) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after )) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH17 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z)  (PreH1 : (0 > (Znth i l_vertex_parent 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (growing_subgraph_state g s_after )) (PreH12 : ((state_vertex_count (s_after)) = n)) (PreH13 : (prim_state_graph_matches rg s_after )) (PreH14 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH15 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH16 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH17 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (state_vertex_count (s_after))) ”
  &&  “ (prim_state_graph_matches rg_2 s_after ) ”
  &&  “ (selected_edges_match_state g 0 s_after l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g 0 matrix result_matrix l_vertex_parent l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_entail_wit_28_3_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth i l_vertex_parent 0) >= n)) (PreH2 : (0 <= (Znth i l_vertex_parent 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full vertex_parent n l_vertex_parent )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (result_matrix_2: (@list (@list Z)))  (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_vertex_parent_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = n) ”
  &&  “ (prim_state_graph_matches rg_2 s_after_2 ) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix_2 l_vertex_parent_2 l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (result_matrix: (@list (@list Z))) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z)  (PreH1 : ((Znth i l_vertex_parent 0) >= n)) (PreH2 : (0 <= (Znth i l_vertex_parent 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St)  (rg_2: G) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (state_vertex_count (s_after))) ”
  &&  “ (prim_state_graph_matches rg_2 s_after ) ”
  &&  “ (selected_edges_match_state g 0 s_after l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g 0 l_vertex_parent l_edge_parent_2 ) ”
  &&  “ (result_matrix_parent_prefix g 0 matrix result_matrix l_vertex_parent l_edge_parent_2 1000000000 (i + 1 ) ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_return_wit_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_vertex_parent: (@list Z)) (result_matrix: (@list (@list Z))) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
|--
  EX (rg_2: G)  (result_matrix_2: (@list (@list Z))) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_matrix_matches result_matrix_2 rg_2 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_vertex_parent: (@list Z)) (result_matrix: (@list (@list Z))) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (rg_2: G) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_matrix_matches result_matrix rg_2 1000000000 ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_1 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH5 : (prim_input_weight_bound n 1000000000 )) (PreH6 : (PrimEnv g src )) (PreH7 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (n > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_2 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((visited + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_3 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (n > 0) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_4 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((lowcost + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_5 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (n > 0) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_6 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg vertex_parent i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((vertex_parent + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg vertex_parent (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_7 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg vertex_parent i n )
|--
  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((lowcost + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lowcost 0 0 n ((@repeat_Z Z) (1000000000) (n)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg vertex_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_8_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= j) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j))) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (l_edge_parent = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((visited + (j * sizeof(INT)))) # Int  |-> (Znth j l_visited 0))
  **  (IntArray.missing_i visited j 0 n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_9_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = i) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) ”
  &&  “ (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent ) ”
  &&  “ ((minIndex = (-1)) -> (min = 1000000000)) ”
  &&  “ ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j))) ”
  &&  (((visited + (j * sizeof(INT)))) # Int  |-> (Znth j l_visited 0))
  **  (IntArray.missing_i visited j 0 n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_10_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) = 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH27 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH28 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH29 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH30 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((Znth j l_visited 0) = 0) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = i) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) ”
  &&  “ (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent ) ”
  &&  “ ((minIndex = (-1)) -> (min = 1000000000)) ”
  &&  “ ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int  |-> (Znth j l_lowcost 0))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_11_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_visited 0) = 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH24 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((Znth j l_visited 0) = 0) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= j) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j))) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (l_edge_parent = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int  |-> (Znth j l_lowcost 0))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_12_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (i = 0)) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH18 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH19 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH20 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH21 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (l_edge_parent = (default_edge_list (n)))) (PreH24 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH25 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((Znth j l_lowcost 0) < min) ”
  &&  “ ((Znth j l_visited 0) = 0) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1)))) ”
  &&  “ ((1 <= j) -> ((min = 0) /\ (minIndex = 0))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j))) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (l_edge_parent = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int  |-> (Znth j l_lowcost 0))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_13_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH12 : (prim_input_weight_bound n 1000000000 )) (PreH13 : (PrimEnv g src )) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent )) (PreH23 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH24 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (lowcost_sum_matches_state s l_lowcost )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH27 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH28 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH29 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH30 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH31 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ ((Znth j l_lowcost 0) < min) ”
  &&  “ ((Znth j l_visited 0) = 0) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = i) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) ”
  &&  “ (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent ) ”
  &&  “ ((minIndex = (-1)) -> (min = 1000000000)) ”
  &&  “ ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int  |-> (Znth j l_lowcost 0))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_14_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : (min = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (minIndex < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (min = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (l_edge_parent = (default_edge_list (n))) ”
  &&  “ (l_vertex_parent = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((visited + (minIndex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_15_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH23 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (lowcost_sum_matches_state s l_lowcost )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH26 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (minIndex <> (-1))) (PreH28 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH29 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH30 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH31 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (minIndex < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = i) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (minIndex <> (-1)) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost) (0))) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent minIndex u v ) ”
  &&  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent ) ”
  &&  (((visited + (minIndex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_16_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH40 : (0 <= j)) (PreH41 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = i) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent0 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 ) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent0 minIndex u v ) ”
  &&  “ (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent0 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost0 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0 ) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int  |-> (Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_17_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH35 : (0 <= j)) (PreH36 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (min = 0) ”
  &&  “ (s_after = (initSt (g) (src))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after)) = 1) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost0 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost0 ) ”
  &&  “ (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (l_edge_parent0 = (default_edge_list (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int  |-> (Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_18_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (1 <= i)) (PreH25 : (i < n)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ ((sizeof(PTR) * n ) = (sizeof(PTR) * n )) ”
  &&  “ (i_2 >= n) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited_2 ) ”
  &&  “ ((state_vertex_count (s)) = i_2) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after l_visited ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_19_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_vertex_parent_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited_2 )) (PreH12 : ((state_vertex_count (s)) = i_2)) (PreH13 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 )) (PreH15 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH16 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH18 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH19 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= minIndex)) (PreH23 : (minIndex < n)) (PreH24 : (i = 0)) (PreH25 : (minIndex = 0)) (PreH26 : (src = 0)) (PreH27 : (2 <= n)) (PreH28 : (n < INT_MAX)) (PreH29 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH30 : (prim_input_weight_bound n 1000000000 )) (PreH31 : (PrimEnv g src )) (PreH32 : (INT_MIN <= min)) (PreH33 : (min <= INT_MAX)) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after l_visited )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH38 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH39 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH40 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH41 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ ((sizeof(PTR) * n ) = (sizeof(PTR) * n )) ”
  &&  “ (i_2 >= n) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited_2 ) ”
  &&  “ ((state_vertex_count (s)) = i_2) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent_2 ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after l_visited ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full vertex_parent n l_vertex_parent_2 )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_20_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (PtrArray.undef_seg mst i n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (n > 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix = (inf_matrix (i) (n) (1000000000))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (PtrArray.undef_seg mst i n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_21_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z) (retval: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.undef_full retval n )
  **  (PtrArray.undef_seg mst i n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix = (inf_matrix (i) (n) (1000000000))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((mst + (i * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (IntArray.undef_full retval n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_22_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (row_ptr: Z) (row_prefix: (@list Z)) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (j: Z) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix = (inf_matrix (i) (n) (1000000000)))) (PreH18 : (row_prefix = ((@repeat_Z Z) (1000000000) (j)))) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (IntArray.undef_seg row_ptr j n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix = (inf_matrix (i) (n) (1000000000))) ”
  &&  “ (row_prefix = ((@repeat_Z Z) (1000000000) (j))) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg row_ptr (j + 1 ) n )
  **  (IntPtrArray2.full mst i result_matrix )
  **  (PtrArray.undef_seg mst (i + 1 ) n )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.seg row_ptr 0 j row_prefix )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_23_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((vertex_parent + (i * sizeof(INT)))) # Int  |-> (Znth i l_vertex_parent 0))
  **  (IntArray.missing_i vertex_parent i 0 n l_vertex_parent )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_24_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (row_ptr: Z) (i: Z) (p: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (p = (Znth i l_vertex_parent 0))) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (growing_subgraph_state g s_after )) (PreH13 : ((state_vertex_count (s_after)) = n)) (PreH14 : (prim_state_graph_matches rg s_after )) (PreH15 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH16 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH17 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH18 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntPtrArray2.missing_i graph n p row_ptr matrix )
  **  (((graph + (p * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth p matrix inhabitant) )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (p = (Znth i l_vertex_parent 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((row_ptr + (i * sizeof(INT)))) # Int  |-> (Znth i (Znth p matrix inhabitant) 0))
  **  (IntArray.missing_i row_ptr i 0 n (Znth p matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n p row_ptr matrix )
  **  (((graph + (p * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_25_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (mst_row: Z) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n p mst_row result_matrix )
  **  (((mst + (p * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full mst_row n (Znth p result_matrix inhabitant) )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (w = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((mst_row + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i mst_row i 0 n (Znth p result_matrix inhabitant) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n p mst_row result_matrix )
  **  (((mst + (p * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_26_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (result_matrix: (@list (@list Z))) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (mst_row: Z) (i: Z) (p: Z) (w: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= p)) (PreH4 : (p < n)) (PreH5 : (w = (Znth i (Znth p matrix inhabitant) 0))) (PreH6 : (p = (Znth i l_vertex_parent 0))) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (growing_subgraph_state g s_after )) (PreH14 : ((state_vertex_count (s_after)) = n)) (PreH15 : (prim_state_graph_matches rg s_after )) (PreH16 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH17 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH18 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH19 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)) )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full mst_row n (Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) inhabitant) )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p < n) ”
  &&  “ (w = (Znth i (Znth p matrix inhabitant) 0)) ”
  &&  “ (p = (Znth i l_vertex_parent 0)) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((mst_row + (p * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i mst_row p 0 n (Znth i (set_matrix_entry (result_matrix) (p) (i) (w)) inhabitant) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.missing_i mst n i mst_row (set_matrix_entry (result_matrix) (p) (i) (w)) )
  **  (((mst + (i * sizeof(PTR)))) # Ptr  |-> mst_row)
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_27_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (result_matrix: (@list (@list Z))) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (visited: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_28_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_lowcost: (@list Z)) (l_vertex_parent: (@list Z)) (result_matrix: (@list (@list Z))) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (lowcost: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full lowcost n l_lowcost )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
.

Definition prim_adjacency_matrix_return_matrix_partial_solve_wit_29_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_vertex_parent: (@list Z)) (result_matrix: (@list (@list Z))) (l_edge_parent: (@list E)) (s_after: St) (rg: G) (i: Z) (mst: Z) (vertex_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((n * sizeof(PTR) ) <= UINT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s_after )) (PreH11 : ((state_vertex_count (s_after)) = n)) (PreH12 : (prim_state_graph_matches rg s_after )) (PreH13 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH14 : (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent )) (PreH15 : (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i )) (PreH16 : ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
  **  (IntArray.full vertex_parent n l_vertex_parent )
|--
  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ ((state_vertex_count (s_after)) = n) ”
  &&  “ (prim_state_graph_matches rg s_after ) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (vertex_parent_matches_edge_parent g src l_vertex_parent l_edge_parent ) ”
  &&  “ (result_matrix_parent_prefix g src matrix result_matrix l_vertex_parent l_edge_parent 1000000000 i ) ”
  &&  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full vertex_parent n l_vertex_parent )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full mst n result_matrix )
.

(* Shallow FunAssertion specs for prim_adjacency_matrix_return_matrix. *)
Definition prim_adjacency_matrix_return_matrix_sig : FuncSig := ([i32;  *  * i32],  *  * i32)%ctype.

Definition prim_adjacency_matrix_return_matrix_low_level_spec : naive_C_Rules.Spec prim_adjacency_matrix_return_matrix_sig :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([i32;  *  * i32],  *  * i32)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G)  (result_matrix: (@list (@list Z))) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_matrix_matches result_matrix rg 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full retval n result_matrix )))
  F.

Definition prim_adjacency_matrix_return_matrix_high_level_spec : naive_C_Rules.Spec prim_adjacency_matrix_return_matrix_sig :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
HoareFun ([i32;  *  * i32],  *  * i32)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G)  (result_matrix: (@list (@list Z))) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_matrix_matches result_matrix rg 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full retval n result_matrix )))
  F.

Definition prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (n: Z) (graph: Z) ,
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix ))
|--
EX (matrix_2: (@list (@list Z))) (g_2: G) (src_2: Z) (X: (unit -> (St -> Prop))) ,
  (“ (src_2 = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((n * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g_2 src_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g_2) (src_2)) (Prim2 (g_2)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2 ))
  **
  (ALL (retval: Z),
  (EX (rg_2: G)  (result_matrix_2: (@list (@list Z))) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_matrix_matches result_matrix_2 rg_2 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2 )
  **  (IntPtrArray2.full retval n result_matrix_2 ))
  -*
  (EX (rg: G)  (result_matrix: (@list (@list Z))) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_matrix_matches result_matrix rg 1000000000 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntPtrArray2.full retval n result_matrix )))
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.
Include array2_Strategy_Correct.
Include graph_matrix_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_1 : prim_adjacency_matrix_return_matrix_safety_wit_1.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_2 : prim_adjacency_matrix_return_matrix_safety_wit_2.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_3 : prim_adjacency_matrix_return_matrix_safety_wit_3.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_4 : prim_adjacency_matrix_return_matrix_safety_wit_4.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_5 : prim_adjacency_matrix_return_matrix_safety_wit_5.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_6 : prim_adjacency_matrix_return_matrix_safety_wit_6.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_7 : prim_adjacency_matrix_return_matrix_safety_wit_7.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_8 : prim_adjacency_matrix_return_matrix_safety_wit_8.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_9 : prim_adjacency_matrix_return_matrix_safety_wit_9.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_10 : prim_adjacency_matrix_return_matrix_safety_wit_10.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_11 : prim_adjacency_matrix_return_matrix_safety_wit_11.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_12 : prim_adjacency_matrix_return_matrix_safety_wit_12.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_13 : prim_adjacency_matrix_return_matrix_safety_wit_13.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_14 : prim_adjacency_matrix_return_matrix_safety_wit_14.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_15 : prim_adjacency_matrix_return_matrix_safety_wit_15.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_16 : prim_adjacency_matrix_return_matrix_safety_wit_16.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_17_boot : prim_adjacency_matrix_return_matrix_safety_wit_17_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_18_boot : prim_adjacency_matrix_return_matrix_safety_wit_18_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_19_boot : prim_adjacency_matrix_return_matrix_safety_wit_19_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_20_boot : prim_adjacency_matrix_return_matrix_safety_wit_20_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_21_boot : prim_adjacency_matrix_return_matrix_safety_wit_21_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_22_boot : prim_adjacency_matrix_return_matrix_safety_wit_22_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_23_boot : prim_adjacency_matrix_return_matrix_safety_wit_23_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_24_boot : prim_adjacency_matrix_return_matrix_safety_wit_24_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_25_boot : prim_adjacency_matrix_return_matrix_safety_wit_25_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_26_boot : prim_adjacency_matrix_return_matrix_safety_wit_26_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_27_boot : prim_adjacency_matrix_return_matrix_safety_wit_27_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_28_boot : prim_adjacency_matrix_return_matrix_safety_wit_28_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_29_boot : prim_adjacency_matrix_return_matrix_safety_wit_29_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_30_boot : prim_adjacency_matrix_return_matrix_safety_wit_30_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_31_boot : prim_adjacency_matrix_return_matrix_safety_wit_31_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_32_boot : prim_adjacency_matrix_return_matrix_safety_wit_32_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_33_boot : prim_adjacency_matrix_return_matrix_safety_wit_33_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_34_boot : prim_adjacency_matrix_return_matrix_safety_wit_34_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_35_boot : prim_adjacency_matrix_return_matrix_safety_wit_35_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_36_boot : prim_adjacency_matrix_return_matrix_safety_wit_36_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_37_boot : prim_adjacency_matrix_return_matrix_safety_wit_37_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_38_boot : prim_adjacency_matrix_return_matrix_safety_wit_38_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_39_boot : prim_adjacency_matrix_return_matrix_safety_wit_39_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_40_boot : prim_adjacency_matrix_return_matrix_safety_wit_40_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_41_boot : prim_adjacency_matrix_return_matrix_safety_wit_41_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_42_boot : prim_adjacency_matrix_return_matrix_safety_wit_42_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_43_boot : prim_adjacency_matrix_return_matrix_safety_wit_43_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_44_boot : prim_adjacency_matrix_return_matrix_safety_wit_44_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_45_boot : prim_adjacency_matrix_return_matrix_safety_wit_45_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_46_boot : prim_adjacency_matrix_return_matrix_safety_wit_46_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_47_boot : prim_adjacency_matrix_return_matrix_safety_wit_47_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_48_boot : prim_adjacency_matrix_return_matrix_safety_wit_48_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_49_boot : prim_adjacency_matrix_return_matrix_safety_wit_49_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_50_boot : prim_adjacency_matrix_return_matrix_safety_wit_50_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_51_boot : prim_adjacency_matrix_return_matrix_safety_wit_51_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_52_boot : prim_adjacency_matrix_return_matrix_safety_wit_52_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_53_boot : prim_adjacency_matrix_return_matrix_safety_wit_53_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_54_boot : prim_adjacency_matrix_return_matrix_safety_wit_54_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_55_boot : prim_adjacency_matrix_return_matrix_safety_wit_55_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_56_boot : prim_adjacency_matrix_return_matrix_safety_wit_56_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_57_boot : prim_adjacency_matrix_return_matrix_safety_wit_57_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_58_boot : prim_adjacency_matrix_return_matrix_safety_wit_58_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_59_boot : prim_adjacency_matrix_return_matrix_safety_wit_59_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_60_boot : prim_adjacency_matrix_return_matrix_safety_wit_60_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_61_boot : prim_adjacency_matrix_return_matrix_safety_wit_61_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_62_boot : prim_adjacency_matrix_return_matrix_safety_wit_62_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_63_boot : prim_adjacency_matrix_return_matrix_safety_wit_63_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_64_boot : prim_adjacency_matrix_return_matrix_safety_wit_64_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_65_boot : prim_adjacency_matrix_return_matrix_safety_wit_65_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_66_running : prim_adjacency_matrix_return_matrix_safety_wit_66_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_67_running : prim_adjacency_matrix_return_matrix_safety_wit_67_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_68_running : prim_adjacency_matrix_return_matrix_safety_wit_68_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_69_running : prim_adjacency_matrix_return_matrix_safety_wit_69_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_70_running : prim_adjacency_matrix_return_matrix_safety_wit_70_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_71_running : prim_adjacency_matrix_return_matrix_safety_wit_71_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_72_running : prim_adjacency_matrix_return_matrix_safety_wit_72_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_73_running : prim_adjacency_matrix_return_matrix_safety_wit_73_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_74_boot : prim_adjacency_matrix_return_matrix_safety_wit_74_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_75_boot : prim_adjacency_matrix_return_matrix_safety_wit_75_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_76_boot : prim_adjacency_matrix_return_matrix_safety_wit_76_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_77_boot : prim_adjacency_matrix_return_matrix_safety_wit_77_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_78_running : prim_adjacency_matrix_return_matrix_safety_wit_78_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_79_running : prim_adjacency_matrix_return_matrix_safety_wit_79_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_80_running : prim_adjacency_matrix_return_matrix_safety_wit_80_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_81_running : prim_adjacency_matrix_return_matrix_safety_wit_81_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_82_running : prim_adjacency_matrix_return_matrix_safety_wit_82_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_83_running : prim_adjacency_matrix_return_matrix_safety_wit_83_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_84_running : prim_adjacency_matrix_return_matrix_safety_wit_84_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_85_running : prim_adjacency_matrix_return_matrix_safety_wit_85_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_86_running : prim_adjacency_matrix_return_matrix_safety_wit_86_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_87_running : prim_adjacency_matrix_return_matrix_safety_wit_87_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_88_running : prim_adjacency_matrix_return_matrix_safety_wit_88_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_89_running : prim_adjacency_matrix_return_matrix_safety_wit_89_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_90_running : prim_adjacency_matrix_return_matrix_safety_wit_90_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_91_running : prim_adjacency_matrix_return_matrix_safety_wit_91_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_92_running : prim_adjacency_matrix_return_matrix_safety_wit_92_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_safety_wit_93_running : prim_adjacency_matrix_return_matrix_safety_wit_93_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_1 : prim_adjacency_matrix_return_matrix_entail_wit_1.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_2 : prim_adjacency_matrix_return_matrix_entail_wit_2.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3 : prim_adjacency_matrix_return_matrix_entail_wit_3.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_4 : prim_adjacency_matrix_return_matrix_entail_wit_4.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5 : prim_adjacency_matrix_return_matrix_entail_wit_5.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_6 : prim_adjacency_matrix_return_matrix_entail_wit_6.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_7_boot : prim_adjacency_matrix_return_matrix_entail_wit_7_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_8_boot : prim_adjacency_matrix_return_matrix_entail_wit_8_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_1_running : prim_adjacency_matrix_return_matrix_entail_wit_17_1_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_2_running : prim_adjacency_matrix_return_matrix_entail_wit_17_2_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_1_running : prim_adjacency_matrix_return_matrix_entail_wit_18_1_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_2_running : prim_adjacency_matrix_return_matrix_entail_wit_18_2_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_1_running : prim_adjacency_matrix_return_matrix_entail_wit_19_1_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_2_running : prim_adjacency_matrix_return_matrix_entail_wit_19_2_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_20_running : prim_adjacency_matrix_return_matrix_entail_wit_20_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_21_running : prim_adjacency_matrix_return_matrix_entail_wit_21_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_22_running : prim_adjacency_matrix_return_matrix_entail_wit_22_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_23_running : prim_adjacency_matrix_return_matrix_entail_wit_23_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_24_running : prim_adjacency_matrix_return_matrix_entail_wit_24_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_25_running : prim_adjacency_matrix_return_matrix_entail_wit_25_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_26_running : prim_adjacency_matrix_return_matrix_entail_wit_26_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_27_running : prim_adjacency_matrix_return_matrix_entail_wit_27_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_1_running : prim_adjacency_matrix_return_matrix_entail_wit_28_1_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_2_running : prim_adjacency_matrix_return_matrix_entail_wit_28_2_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_3_running : prim_adjacency_matrix_return_matrix_entail_wit_28_3_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_return_wit_1_running : prim_adjacency_matrix_return_matrix_return_wit_1_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_1 : prim_adjacency_matrix_return_matrix_partial_solve_wit_1.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_2 : prim_adjacency_matrix_return_matrix_partial_solve_wit_2.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_3 : prim_adjacency_matrix_return_matrix_partial_solve_wit_3.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_4 : prim_adjacency_matrix_return_matrix_partial_solve_wit_4.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_5 : prim_adjacency_matrix_return_matrix_partial_solve_wit_5.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_6 : prim_adjacency_matrix_return_matrix_partial_solve_wit_6.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_7 : prim_adjacency_matrix_return_matrix_partial_solve_wit_7.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_8_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_8_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_9_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_9_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_10_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_10_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_11_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_11_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_12_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_12_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_13_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_13_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_14_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_14_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_15_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_15_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_16_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_16_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_17_boot : prim_adjacency_matrix_return_matrix_partial_solve_wit_17_boot.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_18_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_18_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_19_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_19_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_20_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_20_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_21_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_21_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_22_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_22_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_23_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_23_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_24_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_24_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_25_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_25_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_26_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_26_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_27_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_27_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_28_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_28_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_partial_solve_wit_29_running : prim_adjacency_matrix_return_matrix_partial_solve_wit_29_running.
Axiom proof_of_prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec : prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec.

End VC_Correct.
