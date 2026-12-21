From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P089_1891E_brukhovich_and_exams_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_lib.
Module Export ProgramPredicates := P089_1891E_brukhovich_and_exams_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i64], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([i32; i32;  * i64], i32)%ctype
  (fun '((_ as n), ((_ as k), (_ as a))) =>
  (“ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )))
  (fun '((_ as n), ((_ as k), (_ as a))) retval =>
  (“ (Spec k values retval ) ”
  &&  (Int64Array.full a n values )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int_prefix : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (used: Z),
ALL (contents: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= used) ”
  &&  “ (used <= cap) ”
  &&  (IntArray.seg ptr 0 used contents )
  **  (IntArray.undef_seg ptr used cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition qsort_int_prefix : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT)) ”
  &&  (IntArray.seg base 0 nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.seg base 0 nmemb sorted )))
  F.
End WithCEnv.
End qsort.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
End WithCEnv.
End malloc.
Module cmpi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as A), (_ as B)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100000) ”
  &&  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)))
  (fun '((_ as A), (_ as B)) retval =>
  (“ (retval = (x - y )) ”
  &&  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)))
  F.
End WithCEnv.
End cmpi.
Module gcdll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition gcdll_spec : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (GcdResult a b retval ) ”
  &&  emp))
  F.
End WithCEnv.
End gcdll.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int_prefix : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int_prefix.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition qsort_int_prefix : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.qsort_int_prefix.
End WithCEnv.
End qsort.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
Module cmpi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmpi" ) ) Specs.cmpi.default.
End WithCEnv.
End cmpi.
Module gcdll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition gcdll_spec : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.gcdll_spec.
End WithCEnv.
End gcdll.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
