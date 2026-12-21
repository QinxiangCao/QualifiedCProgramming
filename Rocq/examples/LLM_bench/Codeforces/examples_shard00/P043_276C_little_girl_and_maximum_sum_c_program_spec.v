From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P043_276C_little_girl_and_maximum_sum_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.
Module Export ProgramPredicates := P043_276C_little_girl_and_maximum_sum_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i32;  * i32; i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (values: (@list Z)),
ALL (queries: (@list (Z * Z))),
ALL (lefts: (@list Z)),
ALL (rights: (@list Z)),
HoareFun ([ * i64; i32;  * i32;  * i32; i32], i64)%ctype
  (fun '((_ as a), ((_ as n), ((_ as left), ((_ as right), (_ as q))))) =>
  (“ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength (Z * Z)) (queries)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values))))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 )))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )))
  (fun '((_ as a), ((_ as n), ((_ as left), ((_ as right), (_ as q))))) retval =>
  (EX (values_after: (@list Z)) ,
  “ (Spec values queries retval ) ”
  &&  “ (Permutation values values_after ) ”
  &&  (Int64Array.full a n values_after )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )))
  F.
End WithCEnv.
End solver.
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
Definition default : naive_C_Rules.Spec ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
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
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End WithCEnv.
End qsort.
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
