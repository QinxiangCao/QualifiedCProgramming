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
Module prim_adjacency_matrix.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  *  * i32], i64)%ctype :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([i32;  *  * i32], i64)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_weight rg retval ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  *  * i32], i64)%ctype :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
HoareFun ([i32;  *  * i32], i64)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_weight rg retval ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  F.
End prim_adjacency_matrix.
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
Module prim_adjacency_matrix.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_adjacency_matrix" ) ) Specs.prim_adjacency_matrix.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_adjacency_matrix" ) ) Specs.prim_adjacency_matrix.high_level_spec.
End prim_adjacency_matrix.
Module free_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End free_int_array.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
End FnPtrSpec.

(*----- Function prim_adjacency_matrix -----*)

Definition prim_adjacency_matrix_safety_wit_1 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_2 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_3 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_4 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_5 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_6 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_7 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_8 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_safety_wit_9 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (visited: Z) (lowcost: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> n)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_10 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (visited: Z) (lowcost: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> n)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_11 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (visited: Z) (lowcost: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "i" ) )) # Int  |-> n)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_12_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i >= n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
|--
  “ False ”
.

Definition prim_adjacency_matrix_safety_wit_13_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_safety_wit_14_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_15_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_safety_wit_16_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "min" ) )) # Int  |-> 1000000000)
  **  ((( &( "minIndex" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_17_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = 0)) (PreH14 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH15 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH16 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH17 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_18_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH16 : (growing_subgraph_state g s )) (PreH17 : (visited_matches_state g s l_visited )) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent )) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH24 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH25 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH26 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH27 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_19_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_20_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_21_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_22_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_23_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH28 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_24_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH28 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_25_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_26_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_27_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_28_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_29_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_30_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_31_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (INT_MIN <= min)) (PreH11 : (min <= INT_MAX)) (PreH12 : (i = 0)) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH14 : (min = 0)) (PreH15 : (minIndex = 0)) (PreH16 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH17 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH18 : (l_edge_parent = (default_edge_list (n)))) (PreH19 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_32_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (INT_MIN <= min)) (PreH11 : (min <= INT_MAX)) (PreH12 : (1 <= i)) (PreH13 : (i < n)) (PreH14 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH15 : (growing_subgraph_state g s )) (PreH16 : (visited_matches_state g s l_visited )) (PreH17 : ((state_vertex_count (s)) = i)) (PreH18 : (selected_edges_match_state g src s l_edge_parent )) (PreH19 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH20 : (lowcost_sum_matches_state s l_lowcost )) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (minIndex <> (-1))) (PreH24 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH27 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_33_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 > minIndex)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= minIndex)) (PreH5 : (minIndex < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = 0)) (PreH14 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH15 : (min = 0)) (PreH16 : (minIndex = 0)) (PreH17 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH18 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH19 : (l_edge_parent = (default_edge_list (n)))) (PreH20 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ False ”
.

Definition prim_adjacency_matrix_safety_wit_34_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 > minIndex)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= minIndex)) (PreH5 : (minIndex < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH16 : (growing_subgraph_state g s )) (PreH17 : (visited_matches_state g s l_visited )) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent )) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH24 : (minIndex <> (-1))) (PreH25 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH28 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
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
|--
  “ False ”
.

Definition prim_adjacency_matrix_safety_wit_35_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex >= n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (minIndex <> (-1))) (PreH26 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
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
|--
  “ False ”
.

Definition prim_adjacency_matrix_safety_wit_36_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex >= n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : (min = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ False ”
.

Definition prim_adjacency_matrix_safety_wit_37_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : (min = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_38_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (minIndex <> (-1))) (PreH26 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_39_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : (minIndex = 0)) (PreH16 : (min = 0)) (PreH17 : (s_after = (initSt (g) (src)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH19 : (growing_subgraph_state g s_after )) (PreH20 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH21 : ((state_vertex_count (s_after)) = 1)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH24 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH25 : (l_edge_parent0 = (default_edge_list (n)))) (PreH26 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_40_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH17 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH22 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_41_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH33 : (0 <= j)) (PreH34 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_safety_wit_42_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH38 : (0 <= j)) (PreH39 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_safety_wit_43_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH2 : (w <> 1000000000)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (i = 0)) (PreH16 : (minIndex = 0)) (PreH17 : (min = 0)) (PreH18 : (s_after = (initSt (g) (src)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH20 : (growing_subgraph_state g s_after )) (PreH21 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH22 : ((state_vertex_count (s_after)) = 1)) (PreH23 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH26 : (l_edge_parent0 = (default_edge_list (n)))) (PreH27 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH28 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH29 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH30 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_44_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH2 : (w <> 1000000000)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH19 : (growing_subgraph_state g s )) (PreH20 : (visited_matches_state g s l_visited )) (PreH21 : ((state_vertex_count (s)) = i)) (PreH22 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH23 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH24 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH25 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH26 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH27 : (growing_subgraph_state g s_after )) (PreH28 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH29 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH30 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH33 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_45_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_46_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_47_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_48_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_49_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_50_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_51_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_52_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_53_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (i = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (min = 0)) (PreH19 : (s_after = (initSt (g) (src)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH21 : (growing_subgraph_state g s_after )) (PreH22 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH23 : ((state_vertex_count (s_after)) = 1)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH27 : (l_edge_parent0 = (default_edge_list (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH30 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH31 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_54_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (i = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (min = 0)) (PreH19 : (s_after = (initSt (g) (src)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH21 : (growing_subgraph_state g s_after )) (PreH22 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH23 : ((state_vertex_count (s_after)) = 1)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH27 : (l_edge_parent0 = (default_edge_list (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH30 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH31 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_55_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH20 : (growing_subgraph_state g s )) (PreH21 : (visited_matches_state g s l_visited )) (PreH22 : ((state_vertex_count (s)) = i)) (PreH23 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH24 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH34 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_56_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH20 : (growing_subgraph_state g s )) (PreH21 : (visited_matches_state g s l_visited )) (PreH22 : ((state_vertex_count (s)) = i)) (PreH23 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH24 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH34 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_57_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH34 : (0 <= j)) (PreH35 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_58_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH34 : (0 <= j)) (PreH35 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_59_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH39 : (0 <= j)) (PreH40 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_60_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH39 : (0 <= j)) (PreH40 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_61_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_62_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_63_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_safety_wit_64_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_adjacency_matrix_safety_wit_65_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_safety_wit_66_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_67_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_adjacency_matrix_safety_wit_68_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_69_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_70_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_71_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_72_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_safety_wit_73_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "ret" ) )) # Int64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_74_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "ret" ) )) # Int64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_75_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "ret" ) )) # Int64  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_76_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  ((( &( "ret" ) )) # Int64  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited_2 )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_adjacency_matrix_safety_wit_77_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int64  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ ((ret + (Znth i l_lowcost 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ret + (Znth i l_lowcost 0) )) ”
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int64  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ ((ret + (Znth i l_lowcost 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ret + (Znth i l_lowcost 0) )) ”
).

Definition prim_adjacency_matrix_safety_wit_77_running_split_goal_1 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int64  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ ((ret + (Znth i l_lowcost 0) ) <= INT64_MAX) ”
.

Definition prim_adjacency_matrix_safety_wit_77_running_split_goal_2 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int64  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ ((INT64_MIN) <= (ret + (Znth i l_lowcost 0) )) ”
.

Definition prim_adjacency_matrix_safety_wit_78_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int64  |-> (ret + (Znth i l_lowcost 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_adjacency_matrix_safety_wit_79_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int64  |-> (ret + (Znth i l_lowcost 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "graph" ) )) # Ptr  |-> graph)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_adjacency_matrix_entail_wit_1 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg retval 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg retval 0 n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_1_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition prim_adjacency_matrix_entail_wit_2 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg visited 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_2_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition prim_adjacency_matrix_entail_wit_3 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg retval 0 0 ((@repeat_Z Z) (1000000000) (0)) )
  **  (IntArray.undef_seg retval 0 n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (i)) = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (((@repeat_Z Z) (1000000000) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_3_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (0) (i)) = ((@repeat_Z Z) (0) (n)))
.

Definition prim_adjacency_matrix_entail_wit_3_split_goal_2 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (1000000000) (0)) = (@nil Z))
.

Definition prim_adjacency_matrix_entail_wit_4 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@repeat_Z Z) (1000000000) ((i + 1 ))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((i + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_4_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((i + 1 ))))
.

Definition prim_adjacency_matrix_entail_wit_5 :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (1000000000) (i)) = ((@repeat_Z Z) (1000000000) (n))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_5_split_goal_1 :=
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (1000000000) (i)) = ((@repeat_Z Z) (1000000000) (n)))
.

Definition prim_adjacency_matrix_entail_wit_6_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (visited: Z) (lowcost: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
|--
  “ (0 = 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
.

Definition prim_adjacency_matrix_entail_wit_7_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
|--
  EX (l_visited: (@list Z))  (l_lowcost: (@list Z))  (l_edge_parent: (@list E))  (s: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= 1000000000) ”
  &&  “ (1000000000 <= INT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ ((0 = 0) -> ((1000000000 = 1000000000) /\ ((-1) = (-1)))) ”
  &&  “ ((1 <= 0) -> ((1000000000 = 0) /\ ((-1) = 0))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (l_edge_parent = (default_edge_list (n))) ”
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (i = 0)) (PreH3 : (src = 0)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (prim_input_weight_bound n 1000000000 )) (PreH7 : (PrimEnv g src )) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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

Definition prim_adjacency_matrix_entail_wit_8_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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

Definition prim_adjacency_matrix_entail_wit_8_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (INT_MIN <= (Znth j l_lowcost 0)) ”
  &&  “ ((Znth j l_lowcost 0) <= INT_MAX) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s (j + 1 ) 1000000000 j l_lowcost l_edge_parent_2 ) ”
  &&  “ ((j = (-1)) -> ((Znth j l_lowcost 0) = 1000000000)) ”
  &&  “ ((j <> (-1)) -> ((Znth j l_lowcost 0) = ((@Znth Z) (j) (l_lowcost) (0)))) ”
  &&  “ ((j <> (-1)) -> ((0 <= j) /\ (j < (j + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_8_3_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH28 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH28 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s (j + 1 ) 1000000000 minIndex l_lowcost l_edge_parent_2 ) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_8_4_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_visited 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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

Definition prim_adjacency_matrix_entail_wit_8_5_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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

Definition prim_adjacency_matrix_entail_wit_8_6_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : ((Znth j l_lowcost 0) >= min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ (min_vertex_in_range g s (j + 1 ) 1000000000 minIndex l_lowcost l_edge_parent_2 ) ”
  &&  “ ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < (j + 1 )))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_9_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = 0)) (PreH14 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH15 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH16 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH17 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = 0)) (PreH14 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH15 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH16 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH17 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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

Definition prim_adjacency_matrix_entail_wit_9_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH16 : (growing_subgraph_state g s )) (PreH17 : (visited_matches_state g s l_visited )) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent )) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH24 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH25 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH26 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH27 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St)  (u: Z)  (v: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH16 : (growing_subgraph_state g s )) (PreH17 : (visited_matches_state g s l_visited )) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent )) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH24 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH25 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH26 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH27 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St)  (u: Z)  (v: Z) ,
  “ (j = n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((state_vertex_count (s)) - 1 ))) X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (minIndex <> (-1)) ”
  &&  “ (min = ((@Znth Z) (minIndex) (l_lowcost) (0))) ”
  &&  “ (selected_parent_edge_is_min_cut_edge g s l_edge_parent_2 minIndex ) ”
  &&  “ (selected_parent_pair g s l_edge_parent_2 minIndex u v ) ”
  &&  “ (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent_2 ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_10_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : (min = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0: (@list Z))  (l_edge_parent0: (@list E))  (s_2: St)  (s_after: St)  (row_ptr: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (l_visited_2 = ((@repeat_Z Z) (0) (n))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost0 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH2 : (minIndex < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : (min = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth minIndex matrix inhabitant))) (Znth minIndex matrix inhabitant) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
|--
  EX (s_2: St) ,
  “ (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n))))) ”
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
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
).

Definition prim_adjacency_matrix_entail_wit_10_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (minIndex <> (-1))) (PreH26 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0: (@list Z))  (l_edge_parent0: (@list E))  (s_2: St)  (s_after: St)  (u_2: Z)  (v_2: Z)  (row_ptr: Z) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n) ”
  &&  “ (prim_adjacency_matrix_graph_model n g 1000000000 matrix ) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost0 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH2 : (minIndex < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH26 : (minIndex <> (-1))) (PreH27 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH28 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH29 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH30 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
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
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
).

Definition prim_adjacency_matrix_entail_wit_11_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : (minIndex = 0)) (PreH16 : (min = 0)) (PreH17 : (s_after = (initSt (g) (src)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH19 : (growing_subgraph_state g s_after )) (PreH20 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH21 : ((state_vertex_count (s_after)) = 1)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH24 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH25 : (l_edge_parent0 = (default_edge_list (n)))) (PreH26 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost0 )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent: (@list E))  (s_2: St)  (s_after_2: St) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : (minIndex = 0)) (PreH16 : (min = 0)) (PreH17 : (s_after = (initSt (g) (src)))) (PreH18 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH19 : (growing_subgraph_state g s_after )) (PreH20 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH21 : ((state_vertex_count (s_after)) = 1)) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH24 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH25 : (l_edge_parent0 = (default_edge_list (n)))) (PreH26 : (l_visited = ((@repeat_Z Z) (0) (n)))),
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
  &&  “ (lowcost_sum_matches_state (initSt (g) (0)) ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_11_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH17 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH22 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost0 )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_edge_parent0: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH6 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH17 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH22 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost0 )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )),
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_12_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH34 : (0 <= j)) (PreH35 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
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
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH34 : (0 <= j)) (PreH35 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (((@Znth Z) (j) (l_lowcost_2) (0)) = (Znth j l_lowcost 0)) ”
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
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.missing_i lowcost j 0 n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_12_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH39 : (0 <= j)) (PreH40 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) <> 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH39 : (0 <= j)) (PreH40 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  TT && emp 
|--
  EX (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
  “ (((@Znth Z) (j) (l_lowcost) (0)) = (Znth j l_lowcost 0)) ”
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_13_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH4 : (w >= INT_MIN)) (PreH5 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH7 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH8 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH9 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH10 : (w <> 1000000000)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH18 : (src = 0)) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000 )) (PreH22 : (PrimEnv g src )) (PreH23 : (1 <= i)) (PreH24 : (i < n)) (PreH25 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH27 : (growing_subgraph_state g s )) (PreH28 : (visited_matches_state g s l_visited )) (PreH29 : ((state_vertex_count (s)) = i)) (PreH30 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH31 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH32 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH33 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH34 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH41 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_13_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH4 : (w >= INT_MIN)) (PreH5 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH7 : (w < ((@Znth Z) (j) (l_lowcost) (0)))) (PreH8 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH9 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH10 : (w <> 1000000000)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH18 : (src = 0)) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000 )) (PreH22 : (PrimEnv g src )) (PreH23 : (i = 0)) (PreH24 : (minIndex = 0)) (PreH25 : (min = 0)) (PreH26 : (s_after = (initSt (g) (src)))) (PreH27 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = 1)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH33 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH34 : (l_edge_parent0 = (default_edge_list (n)))) (PreH35 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> w)
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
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
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.full lowcost n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_13_3_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH5 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH7 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH8 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH9 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH10 : (w <> 1000000000)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH18 : (src = 0)) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000 )) (PreH22 : (PrimEnv g src )) (PreH23 : (1 <= i)) (PreH24 : (i < n)) (PreH25 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH27 : (growing_subgraph_state g s )) (PreH28 : (visited_matches_state g s l_visited )) (PreH29 : ((state_vertex_count (s)) = i)) (PreH30 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH31 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH32 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH33 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH34 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH35 : (growing_subgraph_state g s_after )) (PreH36 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH37 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH38 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH39 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH40 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH41 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH42 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH43 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_13_4_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH3 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH4 : (w <> 1000000000)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= minIndex)) (PreH10 : (minIndex < n)) (PreH11 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH12 : (src = 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (prim_input_weight_bound n 1000000000 )) (PreH16 : (PrimEnv g src )) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH5 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH7 : (w >= ((@Znth Z) (j) (l_lowcost) (0)))) (PreH8 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) = 0)) (PreH9 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH10 : (w <> 1000000000)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= minIndex)) (PreH16 : (minIndex < n)) (PreH17 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH18 : (src = 0)) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (prim_input_weight_bound n 1000000000 )) (PreH22 : (PrimEnv g src )) (PreH23 : (i = 0)) (PreH24 : (minIndex = 0)) (PreH25 : (min = 0)) (PreH26 : (s_after = (initSt (g) (src)))) (PreH27 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = 1)) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH33 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH34 : (l_edge_parent0 = (default_edge_list (n)))) (PreH35 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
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
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.full lowcost n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_13_5_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (i = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (min = 0)) (PreH19 : (s_after = (initSt (g) (src)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH21 : (growing_subgraph_state g s_after )) (PreH22 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH23 : ((state_vertex_count (s_after)) = 1)) (PreH24 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH25 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH26 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH27 : (l_edge_parent0 = (default_edge_list (n)))) (PreH28 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH29 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH30 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH31 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH5 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH8 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH9 : (w <> 1000000000)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= minIndex)) (PreH15 : (minIndex < n)) (PreH16 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH17 : (src = 0)) (PreH18 : (2 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (prim_input_weight_bound n 1000000000 )) (PreH21 : (PrimEnv g src )) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (min = 0)) (PreH25 : (s_after = (initSt (g) (src)))) (PreH26 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH27 : (growing_subgraph_state g s_after )) (PreH28 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH29 : ((state_vertex_count (s_after)) = 1)) (PreH30 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH31 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH32 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH33 : (l_edge_parent0 = (default_edge_list (n)))) (PreH34 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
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
  &&  “ (lowcost_sum_matches_state (initSt (g) (src)) l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (((@repeat_Z Z) (0) (n)))) )
  **  (IntArray.full lowcost n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_13_6_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH2 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH3 : (w <> 1000000000)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= minIndex)) (PreH9 : (minIndex < n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (1 <= i)) (PreH17 : (i < n)) (PreH18 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH19 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH20 : (growing_subgraph_state g s )) (PreH21 : (visited_matches_state g s l_visited )) (PreH22 : ((state_vertex_count (s)) = i)) (PreH23 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH24 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH25 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH26 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH27 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH28 : (growing_subgraph_state g s_after )) (PreH29 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH30 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH31 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH34 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH35 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH36 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> selected_row)
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (w: Z) (minIndex: Z) (j: Z) (i: Z) (min: Z) (selected_row: Z) (visited: Z) (lowcost: Z)  (PreH1 : (((@Znth Z) (j) (l_lowcost) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <= INT_MAX)) (PreH3 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) <= INT_MAX)) (PreH4 : (((@Znth Z) (j) (l_lowcost) (0)) >= INT_MIN)) (PreH5 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) >= INT_MIN)) (PreH6 : (((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)) >= INT_MIN)) (PreH7 : (((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)) <> 0)) (PreH8 : (w = ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))) (PreH9 : (w <> 1000000000)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= minIndex)) (PreH15 : (minIndex < n)) (PreH16 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH17 : (src = 0)) (PreH18 : (2 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (prim_input_weight_bound n 1000000000 )) (PreH21 : (PrimEnv g src )) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH25 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH26 : (growing_subgraph_state g s )) (PreH27 : (visited_matches_state g s l_visited )) (PreH28 : ((state_vertex_count (s)) = i)) (PreH29 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH30 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH31 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH32 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH33 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH34 : (growing_subgraph_state g s_after )) (PreH35 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH36 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH37 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH38 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH39 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH40 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH41 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH42 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.missing_i selected_row j 0 ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (((selected_row + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))) (0)))
  **  (IntArray.missing_i visited j 0 n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (((visited + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (((@replace_Znth Z) (minIndex) (1) (l_visited))) (0)))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (((lowcost + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) (l_lowcost) (0)))
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex selected_row matrix )
  **  (IntArray.full selected_row ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
).

Definition prim_adjacency_matrix_entail_wit_13_7_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH34 : (0 <= j)) (PreH35 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (i = 0)) (PreH19 : (minIndex = 0)) (PreH20 : (min = 0)) (PreH21 : (s_after = (initSt (g) (src)))) (PreH22 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH23 : (growing_subgraph_state g s_after )) (PreH24 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH25 : ((state_vertex_count (s_after)) = 1)) (PreH26 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH27 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH28 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH29 : (l_edge_parent0 = (default_edge_list (n)))) (PreH30 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH31 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH32 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH33 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH34 : (0 <= j)) (PreH35 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
  &&  “ (lowcost_sum_matches_state (initSt (g) (0)) l_lowcost ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (0) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_13_8_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH39 : (0 <= j)) (PreH40 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_2: St)  (s_after_2: St)  (u_2: Z)  (v_2: Z) ,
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : ((Znth j ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) 0) = 1000000000)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= minIndex)) (PreH8 : (minIndex < n)) (PreH9 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH10 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH11 : (src = 0)) (PreH12 : (2 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (prim_input_weight_bound n 1000000000 )) (PreH15 : (PrimEnv g src )) (PreH16 : (INT_MIN <= min)) (PreH17 : (min <= INT_MAX)) (PreH18 : (1 <= i)) (PreH19 : (i < n)) (PreH20 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = i)) (PreH25 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH26 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH29 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH30 : (growing_subgraph_state g s_after )) (PreH31 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH32 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH33 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH34 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH35 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH36 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH37 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH38 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH39 : (0 <= j)) (PreH40 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z)))))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_14_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH33 : (0 <= j)) (PreH34 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH33 : (0 <= j)) (PreH34 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_entail_wit_14_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH38 : (0 <= j)) (PreH39 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost0_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent0_2: (@list E))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  ((( &( "j" ) )) # Int  |-> n)
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited_2)) )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH38 : (0 <= j)) (PreH39 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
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
  &&  “ (scan_matrix_row_full_update n g matrix 1000000000 s_after_2 minIndex l_lowcost0_2 l_edge_parent0_2 l_lowcost l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
).

Definition prim_adjacency_matrix_entail_wit_15_1_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (i = 0)) (PreH11 : (minIndex = 0)) (PreH12 : ((i = 0) -> (min = 0))) (PreH13 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after )) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH18 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (i = 0) ”
  &&  “ (minIndex = 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (i = 0)) (PreH11 : (minIndex = 0)) (PreH12 : ((i = 0) -> (min = 0))) (PreH13 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after )) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH18 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (0) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (0 + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (0)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_15_2_boot :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : ((i = 0) -> (min = 0))) (PreH13 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after )) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH18 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= minIndex) ”
  &&  “ (minIndex < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (1 <= i)) (PreH11 : (i < n)) (PreH12 : ((i = 0) -> (min = 0))) (PreH13 : (((1 <= i) /\ (i < n)) -> (min = ((@Znth Z) (minIndex) (l_lowcost0) (0))))) (PreH14 : (INT_MIN <= min)) (PreH15 : (min <= INT_MAX)) (PreH16 : (growing_subgraph_state g s_after )) (PreH17 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH18 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH19 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH20 : (scan_matrix_row_full_update n g matrix 1000000000 s_after minIndex l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH21 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_after_2: St) ,
  “ (growing_subgraph_state g s_after_2 ) ”
  &&  “ (visited_matches_state g s_after_2 ((@replace_Znth Z) (minIndex) (1) (l_visited)) ) ”
  &&  “ ((state_vertex_count (s_after_2)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s_after_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_after_2 l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after_2 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_after_2)) (Prim2_loop (g) (i)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_16_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  EX (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000 )) ”
  &&  “ (min_vertex_in_range g s 0 1000000000 (-1) l_lowcost_2 l_edge_parent_3 ) ”
  &&  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ”
  &&  “ (((-1) <> (-1)) -> (1000000000 = ((@Znth Z) ((-1)) (l_lowcost_2) (0)))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_16_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  EX (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z)  (PreH1 : (i_2 < n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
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
  &&  “ (lowcost_parent_match g s l_lowcost_2 l_edge_parent_3 1000000000 ) ”
  &&  “ (((state_vertex_count (s)) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_3 1000000000 )) ”
  &&  “ (min_vertex_in_range g s 0 1000000000 (-1) l_lowcost_2 l_edge_parent_3 ) ”
  &&  “ (((-1) = (-1)) -> (1000000000 = 1000000000)) ”
  &&  “ (((-1) <> (-1)) -> (1000000000 = ((@Znth Z) ((-1)) (l_lowcost_2) (0)))) ”
  &&  “ (((-1) <> (-1)) -> ((0 <= (-1)) /\ ((-1) < 0))) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_17_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited_2 ) ”
  &&  “ ((state_vertex_count (s)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent_2 ) ”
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
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after l_visited ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (((i + 1 ) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((i + 1 ) - 1 ))) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_17_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited_2 ) ”
  &&  “ ((state_vertex_count (s)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent_2 ) ”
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
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (INT_MIN <= min) ”
  &&  “ (min <= INT_MAX) ”
  &&  “ (growing_subgraph_state g s_after ) ”
  &&  “ (visited_matches_state g s_after l_visited ) ”
  &&  “ ((state_vertex_count (s_after)) = (i + 1 )) ”
  &&  “ (selected_edges_match_state g src s_after l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_after l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= minIndex)) (PreH4 : (minIndex < n)) (PreH5 : (i = 0)) (PreH6 : (minIndex = 0)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (growing_subgraph_state g s_after )) (PreH15 : (visited_matches_state g s_after l_visited )) (PreH16 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH17 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH18 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH19 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s: St) ,
  “ (1 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = (0 + 1 )) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (((0 + 1 ) < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent_2 1000000000 )) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) (((0 + 1 ) - 1 ))) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_18_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  EX (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (lowcost_prefix_sum (0) (l_lowcost_3))) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_3 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_3 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_3 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_3 )
  **  (IntArray.full lowcost n l_lowcost_3 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (1 <= i)) (PreH23 : (i < n)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  TT && emp 
|--
  EX (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (lowcost_prefix_sum (0) (l_lowcost_2))) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g 0 s_2 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_3 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_18_2_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
|--
  EX (l_visited_3: (@list Z))  (l_lowcost_3: (@list Z))  (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (lowcost_prefix_sum (0) (l_lowcost_3))) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_3 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_3 l_edge_parent_3 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_3 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_3 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_3 )
  **  (IntArray.full lowcost n l_lowcost_3 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s_after: St) (i: Z) (minIndex: Z) (min: Z) (l_visited_2: (@list Z)) (l_lowcost_2: (@list Z)) (l_edge_parent_2: (@list E)) (s: St) (i_2: Z)  (PreH1 : (i_2 >= n)) (PreH2 : (1 <= i_2)) (PreH3 : (i_2 <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : (growing_subgraph_state g s )) (PreH10 : (visited_matches_state g s l_visited_2 )) (PreH11 : ((state_vertex_count (s)) = i_2)) (PreH12 : (selected_edges_match_state g src s l_edge_parent_2 )) (PreH13 : (lowcost_parent_match g s l_lowcost_2 l_edge_parent_2 1000000000 )) (PreH14 : (lowcost_sum_matches_state s l_lowcost_2 )) (PreH15 : (lowcost_values_in_range 1000000000 l_lowcost_2 )) (PreH16 : ((i_2 < n) -> (candidate_vertex_exists_in_range n g s l_lowcost_2 l_edge_parent_2 1000000000 ))) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i_2 - 1 ))) X )) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= minIndex)) (PreH21 : (minIndex < n)) (PreH22 : (i = 0)) (PreH23 : (minIndex = 0)) (PreH24 : (src = 0)) (PreH25 : (2 <= n)) (PreH26 : (n < INT_MAX)) (PreH27 : (prim_input_weight_bound n 1000000000 )) (PreH28 : (PrimEnv g src )) (PreH29 : (INT_MIN <= min)) (PreH30 : (min <= INT_MAX)) (PreH31 : (growing_subgraph_state g s_after )) (PreH32 : (visited_matches_state g s_after l_visited )) (PreH33 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH34 : (selected_edges_match_state g src s_after l_edge_parent )) (PreH35 : (lowcost_parent_match g s_after l_lowcost l_edge_parent 1000000000 )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )),
  TT && emp 
|--
  EX (l_edge_parent_3: (@list E))  (s_2: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (lowcost_prefix_sum (0) (l_lowcost_2))) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g 0 s_2 l_edge_parent_3 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_3 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_adjacency_matrix_entail_wit_19_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full lowcost n l_lowcost )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
|--
  EX (l_visited_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((ret + (Znth i l_lowcost 0) ) = (lowcost_prefix_sum ((i + 1 )) (l_lowcost_2))) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s_2 l_lowcost_2 ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost_2 ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (l_edge_parent_2: (@list E))  (s_2: St) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (state_vertex_count (s))) ”
  &&  “ (((lowcost_prefix_sum (i) (l_lowcost)) + (Znth i l_lowcost 0) ) = (lowcost_prefix_sum ((i + 1 )) (l_lowcost))) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent_2 1000000000 ) ”
  &&  emp
).

Definition prim_adjacency_matrix_return_wit_1_running :=
(
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  EX (rg: G) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_weight rg ret ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
) \/
(
forall (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (rg: G) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_weight rg (lowcost_prefix_sum (i) (l_lowcost)) ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  emp
).

Definition prim_adjacency_matrix_partial_solve_wit_1 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
|--
  “ (n > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_partial_solve_wit_2 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((visited + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_partial_solve_wit_3 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_partial_solve_wit_4 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (i: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (src = 0)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (prim_input_weight_bound n 1000000000 )) (PreH8 : (PrimEnv g src )) (PreH9 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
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
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((lowcost + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_partial_solve_wit_5 :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (visited: Z) (lowcost: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (prim_input_weight_bound n 1000000000 )) (PreH5 : (PrimEnv g src )) (PreH6 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
|--
  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((lowcost + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lowcost 0 0 n ((@repeat_Z Z) (1000000000) (n)) )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
.

Definition prim_adjacency_matrix_partial_solve_wit_6_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (i = 0)) (PreH14 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH15 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH16 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH17 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((visited + (j * sizeof(INT)))) # Int  |-> (Znth j l_visited 0))
  **  (IntArray.missing_i visited j 0 n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
.

Definition prim_adjacency_matrix_partial_solve_wit_7_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (src = 0)) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (prim_input_weight_bound n 1000000000 )) (PreH10 : (PrimEnv g src )) (PreH11 : (INT_MIN <= min)) (PreH12 : (min <= INT_MAX)) (PreH13 : (1 <= i)) (PreH14 : (i < n)) (PreH15 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH16 : (growing_subgraph_state g s )) (PreH17 : (visited_matches_state g s l_visited )) (PreH18 : ((state_vertex_count (s)) = i)) (PreH19 : (selected_edges_match_state g src s l_edge_parent )) (PreH20 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH21 : (lowcost_sum_matches_state s l_lowcost )) (PreH22 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH23 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH24 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH25 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH26 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH27 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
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
.

Definition prim_adjacency_matrix_partial_solve_wit_8_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) = 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH25 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH26 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH27 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH28 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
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
.

Definition prim_adjacency_matrix_partial_solve_wit_9_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_visited 0) = 0)) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH17 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH18 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH19 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH20 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH21 : (l_edge_parent = (default_edge_list (n)))) (PreH22 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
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
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int  |-> (Znth j l_lowcost 0))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_partial_solve_wit_10_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (i = 0)) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH17 : ((j = 0) -> ((min = 1000000000) /\ (minIndex = (-1))))) (PreH18 : ((1 <= j) -> ((min = 0) /\ (minIndex = 0)))) (PreH19 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))) (PreH20 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH21 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH22 : (l_edge_parent = (default_edge_list (n)))) (PreH23 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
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
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((lowcost + (j * sizeof(INT)))) # Int  |-> (Znth j l_lowcost 0))
  **  (IntArray.missing_i lowcost j 0 n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

Definition prim_adjacency_matrix_partial_solve_wit_11_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (j: Z) (i: Z) (min: Z) (minIndex: Z) (visited: Z) (lowcost: Z)  (PreH1 : ((Znth j l_lowcost 0) < min)) (PreH2 : ((Znth j l_visited 0) = 0)) (PreH3 : (j < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (src = 0)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (prim_input_weight_bound n 1000000000 )) (PreH12 : (PrimEnv g src )) (PreH13 : (INT_MIN <= min)) (PreH14 : (min <= INT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i < n)) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH18 : (growing_subgraph_state g s )) (PreH19 : (visited_matches_state g s l_visited )) (PreH20 : ((state_vertex_count (s)) = i)) (PreH21 : (selected_edges_match_state g src s l_edge_parent )) (PreH22 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH23 : (lowcost_sum_matches_state s l_lowcost )) (PreH24 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH25 : ((i < n) -> (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 ))) (PreH26 : (min_vertex_in_range g s j 1000000000 minIndex l_lowcost l_edge_parent )) (PreH27 : ((minIndex = (-1)) -> (min = 1000000000))) (PreH28 : ((minIndex <> (-1)) -> (min = ((@Znth Z) (minIndex) (l_lowcost) (0))))) (PreH29 : ((minIndex <> (-1)) -> ((0 <= minIndex) /\ (minIndex < j)))),
  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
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
.

Definition prim_adjacency_matrix_partial_solve_wit_12_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (i = 0)) (PreH15 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )) (PreH16 : (min = 0)) (PreH17 : (minIndex = 0)) (PreH18 : (l_lowcost = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH19 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH20 : (l_edge_parent = (default_edge_list (n)))) (PreH21 : (l_visited = ((@repeat_Z Z) (0) (n)))),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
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
  &&  “ (l_visited = ((@repeat_Z Z) (0) (n))) ”
  &&  (((visited + (minIndex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
.

Definition prim_adjacency_matrix_partial_solve_wit_13_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (u: Z) (v: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (minIndex < n)) (PreH2 : (0 <= minIndex)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= minIndex)) (PreH6 : (minIndex < n)) (PreH7 : (src = 0)) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (prim_input_weight_bound n 1000000000 )) (PreH11 : (PrimEnv g src )) (PreH12 : (INT_MIN <= min)) (PreH13 : (min <= INT_MAX)) (PreH14 : (1 <= i)) (PreH15 : (i < n)) (PreH16 : ((@safeExec St unit) (prim_state_is (s)) (Prim2_loop (g) ((i - 1 ))) X )) (PreH17 : (growing_subgraph_state g s )) (PreH18 : (visited_matches_state g s l_visited )) (PreH19 : ((state_vertex_count (s)) = i)) (PreH20 : (selected_edges_match_state g src s l_edge_parent )) (PreH21 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH22 : (lowcost_sum_matches_state s l_lowcost )) (PreH23 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH24 : (candidate_vertex_exists_in_range n g s l_lowcost l_edge_parent 1000000000 )) (PreH25 : (minIndex <> (-1))) (PreH26 : (min = ((@Znth Z) (minIndex) (l_lowcost) (0)))) (PreH27 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent minIndex )) (PreH28 : (selected_parent_pair g s l_edge_parent minIndex u v )) (PreH29 : (min_vertex_in_range g s n 1000000000 minIndex l_lowcost l_edge_parent )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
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
.

Definition prim_adjacency_matrix_partial_solve_wit_14_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (i = 0)) (PreH18 : (minIndex = 0)) (PreH19 : (min = 0)) (PreH20 : (s_after = (initSt (g) (src)))) (PreH21 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (0)) X )) (PreH22 : (growing_subgraph_state g s_after )) (PreH23 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH24 : ((state_vertex_count (s_after)) = 1)) (PreH25 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH26 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH27 : (l_lowcost0 = ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))))) (PreH28 : (l_edge_parent0 = (default_edge_list (n)))) (PreH29 : (l_visited = ((@repeat_Z Z) (0) (n)))) (PreH30 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH31 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH32 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH33 : (0 <= j)) (PreH34 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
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
.

Definition prim_adjacency_matrix_partial_solve_wit_15_boot :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost0: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent0: (@list E)) (l_edge_parent: (@list E)) (s: St) (s_after: St) (u: Z) (v: Z) (row_ptr: Z) (j: Z) (i: Z) (minIndex: Z) (min: Z) (visited: Z) (lowcost: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= minIndex)) (PreH7 : (minIndex < n)) (PreH8 : (((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) = n)) (PreH9 : (prim_adjacency_matrix_graph_model n g 1000000000 matrix )) (PreH10 : (src = 0)) (PreH11 : (2 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (prim_input_weight_bound n 1000000000 )) (PreH14 : (PrimEnv g src )) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i < n)) (PreH19 : (min = ((@Znth Z) (minIndex) (l_lowcost0) (0)))) (PreH20 : ((@safeExec St unit) (prim_state_is (s_after)) (Prim2_loop (g) (i)) X )) (PreH21 : (growing_subgraph_state g s )) (PreH22 : (visited_matches_state g s l_visited )) (PreH23 : ((state_vertex_count (s)) = i)) (PreH24 : (selected_edges_match_state g src s l_edge_parent0 )) (PreH25 : (lowcost_parent_match g s l_lowcost0 l_edge_parent0 1000000000 )) (PreH26 : (selected_parent_edge_is_min_cut_edge g s l_edge_parent0 minIndex )) (PreH27 : (selected_parent_pair g s l_edge_parent0 minIndex u v )) (PreH28 : (selected_parent_add_to_mst g s s_after l_edge_parent0 minIndex )) (PreH29 : (growing_subgraph_state g s_after )) (PreH30 : (visited_matches_state g s_after ((@replace_Znth Z) (minIndex) (1) (l_visited)) )) (PreH31 : ((state_vertex_count (s_after)) = (i + 1 ))) (PreH32 : (selected_edges_match_state g src s_after l_edge_parent0 )) (PreH33 : (lowcost_sum_matches_state s_after l_lowcost0 )) (PreH34 : (lowcost_values_in_range 1000000000 l_lowcost0 )) (PreH35 : (scan_matrix_row_prefix_update g matrix 1000000000 s_after minIndex j l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent )) (PreH36 : (lowcost_sum_matches_state s_after l_lowcost )) (PreH37 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH38 : (0 <= j)) (PreH39 : (j <= ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))))),
  (IntPtrArray2.missing_i graph n minIndex row_ptr matrix )
  **  (((graph + (minIndex * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))))) ((@Znth (@list Z)) (minIndex) (matrix) ((@nil Z))) )
  **  (IntArray.full visited n ((@replace_Znth Z) (minIndex) (1) (l_visited)) )
  **  (IntArray.full lowcost n l_lowcost )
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
.

Definition prim_adjacency_matrix_partial_solve_wit_16_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (lowcost_prefix_sum (i) (l_lowcost))) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((lowcost + (i * sizeof(INT)))) # Int  |-> (Znth i l_lowcost 0))
  **  (IntArray.missing_i lowcost i 0 n l_lowcost )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
.

Definition prim_adjacency_matrix_partial_solve_wit_17_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (visited: Z) (lowcost: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (lowcost_prefix_sum (i) (l_lowcost))) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full visited n l_visited )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
.

Definition prim_adjacency_matrix_partial_solve_wit_18_running :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (graph: Z) (l_visited: (@list Z)) (l_lowcost: (@list Z)) (l_edge_parent: (@list E)) (s: St) (i: Z) (ret: Z) (lowcost: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (lowcost_prefix_sum (i) (l_lowcost)))) (PreH5 : (src = 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (prim_input_weight_bound n 1000000000 )) (PreH9 : (PrimEnv g src )) (PreH10 : (growing_subgraph_state g s )) (PreH11 : (visited_matches_state g s l_visited )) (PreH12 : ((state_vertex_count (s)) = n)) (PreH13 : (selected_edges_match_state g src s l_edge_parent )) (PreH14 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH15 : (lowcost_sum_matches_state s l_lowcost )) (PreH16 : (lowcost_values_in_range 1000000000 l_lowcost )) (PreH17 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
  **  (IntArray.full lowcost n l_lowcost )
|--
  “ (i >= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (lowcost_prefix_sum (i) (l_lowcost))) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (lowcost_sum_matches_state s l_lowcost ) ”
  &&  “ (lowcost_values_in_range 1000000000 l_lowcost ) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full lowcost n l_lowcost )
  **  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )
.

(* Shallow FunAssertion specs for prim_adjacency_matrix. *)
Definition prim_adjacency_matrix_sig : FuncSig := ([i32;  *  * i32], i64)%ctype.

Definition prim_adjacency_matrix_low_level_spec : naive_C_Rules.Spec prim_adjacency_matrix_sig :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([i32;  *  * i32], i64)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_weight rg retval ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  F.

Definition prim_adjacency_matrix_high_level_spec : naive_C_Rules.Spec prim_adjacency_matrix_sig :=
  fun F =>
ALL (matrix: (@list (@list Z))),
ALL (g: G),
ALL (src: Z),
HoareFun ([i32;  *  * i32], i64)%ctype
  (fun '((_ as n), (_ as graph)) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  (fun '((_ as n), (_ as graph)) retval =>
  (EX (rg: G) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_weight rg retval ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
  F.

Definition prim_adjacency_matrix_low_level_spec_entail_high_level_spec :=
forall (matrix: (@list (@list Z))) (g: G) (src: Z) (n: Z) (graph: Z) ,
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix ))
|--
EX (matrix_2: (@list (@list Z))) (g_2: G) (src_2: Z) (X: (unit -> (St -> Prop))) ,
  (“ (src_2 = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (prim_input_weight_bound n 1000000000 ) ”
  &&  “ (PrimEnv g_2 src_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g_2) (src_2)) (Prim2 (g_2)) X ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2 ))
  **
  (ALL (retval: Z),
  (EX (rg_2: G) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_weight rg_2 retval ) ”
  &&  “ (prim_result_weight_in_int64_range rg_2 ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g_2) (1000000000)) graph matrix_2 ))
  -*
  (EX (rg: G) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_weight rg retval ) ”
  &&  “ (prim_result_weight_in_int64_range rg ) ”
  &&  (GraphMatrixPtr.store_graph n (prim_adjacency_matrix_graph_model (n) (g) (1000000000)) graph matrix )))
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.
Include array2_Strategy_Correct.
Include graph_matrix_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_prim_adjacency_matrix_safety_wit_1 : prim_adjacency_matrix_safety_wit_1.
Axiom proof_of_prim_adjacency_matrix_safety_wit_2 : prim_adjacency_matrix_safety_wit_2.
Axiom proof_of_prim_adjacency_matrix_safety_wit_3 : prim_adjacency_matrix_safety_wit_3.
Axiom proof_of_prim_adjacency_matrix_safety_wit_4 : prim_adjacency_matrix_safety_wit_4.
Axiom proof_of_prim_adjacency_matrix_safety_wit_5 : prim_adjacency_matrix_safety_wit_5.
Axiom proof_of_prim_adjacency_matrix_safety_wit_6 : prim_adjacency_matrix_safety_wit_6.
Axiom proof_of_prim_adjacency_matrix_safety_wit_7 : prim_adjacency_matrix_safety_wit_7.
Axiom proof_of_prim_adjacency_matrix_safety_wit_8 : prim_adjacency_matrix_safety_wit_8.
Axiom proof_of_prim_adjacency_matrix_safety_wit_9 : prim_adjacency_matrix_safety_wit_9.
Axiom proof_of_prim_adjacency_matrix_safety_wit_10 : prim_adjacency_matrix_safety_wit_10.
Axiom proof_of_prim_adjacency_matrix_safety_wit_11 : prim_adjacency_matrix_safety_wit_11.
Axiom proof_of_prim_adjacency_matrix_safety_wit_12_boot : prim_adjacency_matrix_safety_wit_12_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_13_boot : prim_adjacency_matrix_safety_wit_13_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_14_boot : prim_adjacency_matrix_safety_wit_14_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_15_boot : prim_adjacency_matrix_safety_wit_15_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_16_boot : prim_adjacency_matrix_safety_wit_16_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_17_boot : prim_adjacency_matrix_safety_wit_17_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_18_boot : prim_adjacency_matrix_safety_wit_18_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_19_boot : prim_adjacency_matrix_safety_wit_19_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_20_boot : prim_adjacency_matrix_safety_wit_20_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_21_boot : prim_adjacency_matrix_safety_wit_21_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_22_boot : prim_adjacency_matrix_safety_wit_22_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_23_boot : prim_adjacency_matrix_safety_wit_23_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_24_boot : prim_adjacency_matrix_safety_wit_24_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_25_boot : prim_adjacency_matrix_safety_wit_25_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_26_boot : prim_adjacency_matrix_safety_wit_26_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_27_boot : prim_adjacency_matrix_safety_wit_27_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_28_boot : prim_adjacency_matrix_safety_wit_28_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_29_boot : prim_adjacency_matrix_safety_wit_29_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_30_boot : prim_adjacency_matrix_safety_wit_30_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_31_boot : prim_adjacency_matrix_safety_wit_31_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_32_boot : prim_adjacency_matrix_safety_wit_32_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_33_boot : prim_adjacency_matrix_safety_wit_33_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_34_boot : prim_adjacency_matrix_safety_wit_34_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_35_boot : prim_adjacency_matrix_safety_wit_35_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_36_boot : prim_adjacency_matrix_safety_wit_36_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_37_boot : prim_adjacency_matrix_safety_wit_37_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_38_boot : prim_adjacency_matrix_safety_wit_38_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_39_boot : prim_adjacency_matrix_safety_wit_39_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_40_boot : prim_adjacency_matrix_safety_wit_40_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_41_boot : prim_adjacency_matrix_safety_wit_41_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_42_boot : prim_adjacency_matrix_safety_wit_42_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_43_boot : prim_adjacency_matrix_safety_wit_43_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_44_boot : prim_adjacency_matrix_safety_wit_44_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_45_boot : prim_adjacency_matrix_safety_wit_45_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_46_boot : prim_adjacency_matrix_safety_wit_46_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_47_boot : prim_adjacency_matrix_safety_wit_47_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_48_boot : prim_adjacency_matrix_safety_wit_48_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_49_boot : prim_adjacency_matrix_safety_wit_49_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_50_boot : prim_adjacency_matrix_safety_wit_50_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_51_boot : prim_adjacency_matrix_safety_wit_51_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_52_boot : prim_adjacency_matrix_safety_wit_52_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_53_boot : prim_adjacency_matrix_safety_wit_53_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_54_boot : prim_adjacency_matrix_safety_wit_54_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_55_boot : prim_adjacency_matrix_safety_wit_55_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_56_boot : prim_adjacency_matrix_safety_wit_56_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_57_boot : prim_adjacency_matrix_safety_wit_57_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_58_boot : prim_adjacency_matrix_safety_wit_58_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_59_boot : prim_adjacency_matrix_safety_wit_59_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_60_boot : prim_adjacency_matrix_safety_wit_60_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_61_running : prim_adjacency_matrix_safety_wit_61_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_62_running : prim_adjacency_matrix_safety_wit_62_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_63_running : prim_adjacency_matrix_safety_wit_63_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_64_running : prim_adjacency_matrix_safety_wit_64_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_65_running : prim_adjacency_matrix_safety_wit_65_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_66_running : prim_adjacency_matrix_safety_wit_66_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_67_running : prim_adjacency_matrix_safety_wit_67_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_68_running : prim_adjacency_matrix_safety_wit_68_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_69_boot : prim_adjacency_matrix_safety_wit_69_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_70_boot : prim_adjacency_matrix_safety_wit_70_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_71_boot : prim_adjacency_matrix_safety_wit_71_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_72_boot : prim_adjacency_matrix_safety_wit_72_boot.
Axiom proof_of_prim_adjacency_matrix_safety_wit_73_running : prim_adjacency_matrix_safety_wit_73_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_74_running : prim_adjacency_matrix_safety_wit_74_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_75_running : prim_adjacency_matrix_safety_wit_75_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_76_running : prim_adjacency_matrix_safety_wit_76_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_77_running : prim_adjacency_matrix_safety_wit_77_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_78_running : prim_adjacency_matrix_safety_wit_78_running.
Axiom proof_of_prim_adjacency_matrix_safety_wit_79_running : prim_adjacency_matrix_safety_wit_79_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_1 : prim_adjacency_matrix_entail_wit_1.
Axiom proof_of_prim_adjacency_matrix_entail_wit_2 : prim_adjacency_matrix_entail_wit_2.
Axiom proof_of_prim_adjacency_matrix_entail_wit_3 : prim_adjacency_matrix_entail_wit_3.
Axiom proof_of_prim_adjacency_matrix_entail_wit_4 : prim_adjacency_matrix_entail_wit_4.
Axiom proof_of_prim_adjacency_matrix_entail_wit_5 : prim_adjacency_matrix_entail_wit_5.
Axiom proof_of_prim_adjacency_matrix_entail_wit_6_boot : prim_adjacency_matrix_entail_wit_6_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_7_boot : prim_adjacency_matrix_entail_wit_7_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_8_1_boot : prim_adjacency_matrix_entail_wit_8_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_8_2_boot : prim_adjacency_matrix_entail_wit_8_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_8_3_boot : prim_adjacency_matrix_entail_wit_8_3_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_8_4_boot : prim_adjacency_matrix_entail_wit_8_4_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_8_5_boot : prim_adjacency_matrix_entail_wit_8_5_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_8_6_boot : prim_adjacency_matrix_entail_wit_8_6_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_9_1_boot : prim_adjacency_matrix_entail_wit_9_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_9_2_boot : prim_adjacency_matrix_entail_wit_9_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_10_1_boot : prim_adjacency_matrix_entail_wit_10_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_10_2_boot : prim_adjacency_matrix_entail_wit_10_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_11_1_boot : prim_adjacency_matrix_entail_wit_11_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_11_2_boot : prim_adjacency_matrix_entail_wit_11_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_12_1_boot : prim_adjacency_matrix_entail_wit_12_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_12_2_boot : prim_adjacency_matrix_entail_wit_12_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_1_boot : prim_adjacency_matrix_entail_wit_13_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_2_boot : prim_adjacency_matrix_entail_wit_13_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_3_boot : prim_adjacency_matrix_entail_wit_13_3_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_4_boot : prim_adjacency_matrix_entail_wit_13_4_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_5_boot : prim_adjacency_matrix_entail_wit_13_5_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_6_boot : prim_adjacency_matrix_entail_wit_13_6_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_7_boot : prim_adjacency_matrix_entail_wit_13_7_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_13_8_boot : prim_adjacency_matrix_entail_wit_13_8_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_14_1_boot : prim_adjacency_matrix_entail_wit_14_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_14_2_boot : prim_adjacency_matrix_entail_wit_14_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_15_1_boot : prim_adjacency_matrix_entail_wit_15_1_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_15_2_boot : prim_adjacency_matrix_entail_wit_15_2_boot.
Axiom proof_of_prim_adjacency_matrix_entail_wit_16_1_running : prim_adjacency_matrix_entail_wit_16_1_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_16_2_running : prim_adjacency_matrix_entail_wit_16_2_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_17_1_running : prim_adjacency_matrix_entail_wit_17_1_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_17_2_running : prim_adjacency_matrix_entail_wit_17_2_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_18_1_running : prim_adjacency_matrix_entail_wit_18_1_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_18_2_running : prim_adjacency_matrix_entail_wit_18_2_running.
Axiom proof_of_prim_adjacency_matrix_entail_wit_19_running : prim_adjacency_matrix_entail_wit_19_running.
Axiom proof_of_prim_adjacency_matrix_return_wit_1_running : prim_adjacency_matrix_return_wit_1_running.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_1 : prim_adjacency_matrix_partial_solve_wit_1.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_2 : prim_adjacency_matrix_partial_solve_wit_2.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_3 : prim_adjacency_matrix_partial_solve_wit_3.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_4 : prim_adjacency_matrix_partial_solve_wit_4.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_5 : prim_adjacency_matrix_partial_solve_wit_5.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_6_boot : prim_adjacency_matrix_partial_solve_wit_6_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_7_boot : prim_adjacency_matrix_partial_solve_wit_7_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_8_boot : prim_adjacency_matrix_partial_solve_wit_8_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_9_boot : prim_adjacency_matrix_partial_solve_wit_9_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_10_boot : prim_adjacency_matrix_partial_solve_wit_10_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_11_boot : prim_adjacency_matrix_partial_solve_wit_11_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_12_boot : prim_adjacency_matrix_partial_solve_wit_12_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_13_boot : prim_adjacency_matrix_partial_solve_wit_13_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_14_boot : prim_adjacency_matrix_partial_solve_wit_14_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_15_boot : prim_adjacency_matrix_partial_solve_wit_15_boot.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_16_running : prim_adjacency_matrix_partial_solve_wit_16_running.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_17_running : prim_adjacency_matrix_partial_solve_wit_17_running.
Axiom proof_of_prim_adjacency_matrix_partial_solve_wit_18_running : prim_adjacency_matrix_partial_solve_wit_18_running.
Axiom proof_of_prim_adjacency_matrix_low_level_spec_entail_high_level_spec : prim_adjacency_matrix_low_level_spec_entail_high_level_spec.

End VC_Correct.
