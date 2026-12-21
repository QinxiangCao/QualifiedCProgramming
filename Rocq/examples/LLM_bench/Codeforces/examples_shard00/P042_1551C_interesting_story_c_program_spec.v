From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P042_1551C_interesting_story_c_program.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.
Module Export ProgramPredicates := P042_1551C_interesting_story_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i8; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (words_data: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i8; i32], i32)%ctype
  (fun '((_ as words), (_ as n)) =>
  (“ (1 <= ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (((@Zlength (@list Z)) (words_data)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant))))) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  (CharPtrArray2.full words n rows )))
  (fun '((_ as words), (_ as n)) retval =>
  (“ (Spec words_data retval ) ”
  &&  (CharPtrArray2.full words n rows )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT)) ”
  &&  (IntArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (decreasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.full base nmemb sorted )))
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
Module strncat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncat.default.
End WithCEnv.
End strncat.
Module strcat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcat.default.
End WithCEnv.
End strcat.
Module strncpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncpy.default.
End WithCEnv.
End strncpy.
Module strcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcpy.default.
End WithCEnv.
End strcpy.
Module strncmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32], i32)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncmp.default.
End WithCEnv.
End strncmp.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcmp.default.
End WithCEnv.
End strcmp.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strchr.default.
End WithCEnv.
End strchr.
Module memchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memchr.default.
End WithCEnv.
End memchr.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memset.default.
End WithCEnv.
End memset.
Module memmove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memmove.default.
End WithCEnv.
End memmove.
Module memcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memcpy.default.
End WithCEnv.
End memcpy.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strlen.default.
End WithCEnv.
End strlen.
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
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End WithCEnv.
End qsort.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
Module strncat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strncat.default.
End WithCEnv.
End strncat.
Module strcat.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strcat.default.
End WithCEnv.
End strcat.
Module strncpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strncpy.default.
End WithCEnv.
End strncpy.
Module strcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strcpy.default.
End WithCEnv.
End strcpy.
Module strncmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strncmp.default.
End WithCEnv.
End strncmp.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strcmp.default.
End WithCEnv.
End strcmp.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strchr.default.
End WithCEnv.
End strchr.
Module memchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memchr.default.
End WithCEnv.
End memchr.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memset.default.
End WithCEnv.
End memset.
Module memmove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memmove.default.
End WithCEnv.
End memmove.
Module memcpy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.memcpy.default.
End WithCEnv.
End memcpy.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strlen.default.
End WithCEnv.
End strlen.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
