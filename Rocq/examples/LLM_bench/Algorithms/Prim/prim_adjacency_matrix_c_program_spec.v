From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Export prim_adjacency_matrix_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Module Export ProgramPredicates := prim_adjacency_matrix_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module prim_adjacency_matrix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End prim_adjacency_matrix.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  ((IntArray.undef_full retval n )))
  F.
End WithCEnv.
End malloc_int_array.
End Specs.

Module FnPtrSpec.
Module prim_adjacency_matrix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_adjacency_matrix" ) ) Specs.prim_adjacency_matrix.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_adjacency_matrix" ) ) Specs.prim_adjacency_matrix.high_level_spec.
End WithCEnv.
End prim_adjacency_matrix.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End WithCEnv.
End malloc_int_array.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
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

End NamedFunctionSpecs.
