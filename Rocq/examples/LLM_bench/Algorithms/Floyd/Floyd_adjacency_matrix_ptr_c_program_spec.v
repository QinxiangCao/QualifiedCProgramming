From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Export Floyd_adjacency_matrix_ptr_c_program.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.Floyd.Floyd.
Require Import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_lib.
Import FloydGraph.
Import FloydAdjacencyMatrix2Darray.
Module Export ProgramPredicates := Floyd_adjacency_matrix_ptr_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module floyd_adjacency_matrix_ptr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  *  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  *  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.
End WithCEnv.
End floyd_adjacency_matrix_ptr.
Module graph_matrix_ptr_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * i32; i32],  * i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i32; i32],  * i32)%ctype
  (fun '((_ as dist), (_ as index)) =>
  (“ (0 <= index) ”
  &&  “ (index < 10) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist rows )))
  (fun '((_ as dist), (_ as index)) retval =>
  (EX (row_ptr: Z) ,
  “ (retval = row_ptr) ”
  &&  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist index row_ptr rows )))
  F.
End WithCEnv.
End graph_matrix_ptr_row.
End Specs.

Module FnPtrSpec.
Module floyd_adjacency_matrix_ptr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "floyd_adjacency_matrix_ptr" ) ) Specs.floyd_adjacency_matrix_ptr.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "floyd_adjacency_matrix_ptr" ) ) Specs.floyd_adjacency_matrix_ptr.high_level_spec.
End WithCEnv.
End floyd_adjacency_matrix_ptr.
Module graph_matrix_ptr_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "graph_matrix_ptr_row" ) ) Specs.graph_matrix_ptr_row.low_level_spec.
End WithCEnv.
End graph_matrix_ptr_row.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition floyd_adjacency_matrix_ptr_sig : FuncSig := ([i32;  *  * i32], void)%ctype.

Definition floyd_adjacency_matrix_ptr_low_level_spec : naive_C_Rules.Spec floyd_adjacency_matrix_ptr_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.

Definition floyd_adjacency_matrix_ptr_high_level_spec : naive_C_Rules.Spec floyd_adjacency_matrix_ptr_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.

End NamedFunctionSpecs.
