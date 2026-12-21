From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P071_2044H_hard_demon_problem_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.
Module Export ProgramPredicates := P071_2044H_hard_demon_problem_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i64; i32;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (((Z * Z) * Z) * Z)),
ALL (matrix_data: (@list Z)),
ALL (queries_data: (@list (((Z * Z) * Z) * Z))),
ALL (raw_queries: (@list Z)),
HoareFun ([i32;  * i64; i32;  * i32;  * i64], void)%ctype
  (fun '((_ as n), ((_ as matrix), ((_ as q), ((_ as queries), (_ as out))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (((@Zlength Z) (matrix_data)) = (n * n )) ”
  &&  “ (MatrixValuesBounded matrix_data n ) ”
  &&  “ (1 <= ((@Zlength (((Z * Z) * Z) * Z)) (queries_data))) ”
  &&  “ (((@Zlength (((Z * Z) * Z) * Z)) (queries_data)) <= 1000000) ”
  &&  “ (QueriesBounded queries_data n ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (((Z * Z) * Z) * Z)) (queries_data)))) -> (((((0 <= (zquad_1 ((Znth i queries_data inhabitant)))) /\ ((zquad_1 ((Znth i queries_data inhabitant))) <= (zquad_3 ((Znth i queries_data inhabitant))))) /\ ((zquad_3 ((Znth i queries_data inhabitant))) < n)) /\ ((0 <= (zquad_2 ((Znth i queries_data inhabitant)))) /\ ((zquad_2 ((Znth i queries_data inhabitant))) <= (zquad_4 ((Znth i queries_data inhabitant)))))) /\ ((zquad_4 ((Znth i queries_data inhabitant))) < n))) ”
  &&  “ (q = ((@Zlength (((Z * Z) * Z) * Z)) (queries_data))) ”
  &&  “ (RawQueriesEncode queries_data raw_queries ) ”
  &&  (Int64Array.full matrix (n * n ) matrix_data )
  **  (IntArray.full queries (4 * q ) raw_queries )
  **  (Int64Array.undef_full out q )))
  (fun '((_ as n), ((_ as matrix), ((_ as q), ((_ as queries), (_ as out))))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec matrix_data n queries_data result ) ”
  &&  (Int64Array.full matrix (n * n ) matrix_data )
  **  (IntArray.full queries (4 * q ) raw_queries )
  **  (Int64Array.full out q result )))
  F.
End WithCEnv.
End solver.
Module rect.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition rect_spec : naive_C_Rules.Spec ([ * i64; i32; i32; i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (bound: Z),
HoareFun ([ * i64; i32; i32; i32; i32; i32], i64)%ctype
  (fun '((_ as p), ((_ as stride), ((_ as x1), ((_ as y1), ((_ as x2), (_ as y2)))))) =>
  (“ (2 <= stride) ”
  &&  “ (stride <= 2001) ”
  &&  “ (1 <= x1) ”
  &&  “ (x1 <= x2) ”
  &&  “ (x2 < stride) ”
  &&  “ (1 <= y1) ”
  &&  “ (y1 <= y2) ”
  &&  “ (y2 < stride) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 4002000000000000) ”
  &&  “ (((@Zlength Z) (values)) = (stride * stride )) ”
  &&  “ (RectanglesBounded values stride bound ) ”
  &&  “ (RectIntermediatesSafe values stride ) ”
  &&  (Int64Array.full p (stride * stride ) values )))
  (fun '((_ as p), ((_ as stride), ((_ as x1), ((_ as y1), ((_ as x2), (_ as y2)))))) retval =>
  (“ (retval = (RectLookup (values) (stride) (x1) (y1) (x2) (y2))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= bound) ”
  &&  (Int64Array.full p (stride * stride ) values )))
  F.
End WithCEnv.
End rect.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int64 : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (Int64Array.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int64 : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End WithCEnv.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module rect.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition rect_spec : Assertion :=
  func_ptr_spec ( &( "rect" ) ) Specs.rect.rect_spec.
End WithCEnv.
End rect.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int64 : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int64.
End WithCEnv.
End calloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
