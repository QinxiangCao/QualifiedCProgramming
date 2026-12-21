From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P055_567C_geometric_progression_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.
Module Export ProgramPredicates := P055_567C_geometric_progression_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32; i64], i64)%ctype
  (fun '((_ as input), ((_ as n), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full input n values )))
  (fun '((_ as input), ((_ as n), (_ as k))) retval =>
  (“ (Spec k values retval ) ”
  &&  (Int64Array.full input n values )))
  F.
End WithCEnv.
End solver.
Module lower_bound_ll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32; i64], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as x))) =>
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (increasing values ) ”
  &&  (Int64Array.seg a 0 n values )))
  (fun '((_ as a), ((_ as n), (_ as x))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (LowerBoundResult values x retval ) ”
  &&  (Int64Array.seg a 0 n values )))
  F.
End WithCEnv.
End lower_bound_ll.
Module cmp_ll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (vx: Z),
ALL (vy: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (CompareResult vx vy retval ) ”
  &&  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)))
  F.
End WithCEnv.
End cmp_ll.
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
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition qsort_int64 : naive_C_Rules.Spec ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  (Int64Array.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (Int64Array.full base nmemb sorted )))
  F.
End WithCEnv.
End qsort.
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
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int64 : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT64) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.undef_full retval cap )))
  F.
End WithCEnv.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module lower_bound_ll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lower_bound_ll" ) ) Specs.lower_bound_ll.default.
End WithCEnv.
End lower_bound_ll.
Module cmp_ll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_ll" ) ) Specs.cmp_ll.default.
End WithCEnv.
End cmp_ll.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition qsort_int64 : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.qsort_int64.
End WithCEnv.
End qsort.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int64 : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int64.
End WithCEnv.
End calloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int64 : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int64.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
