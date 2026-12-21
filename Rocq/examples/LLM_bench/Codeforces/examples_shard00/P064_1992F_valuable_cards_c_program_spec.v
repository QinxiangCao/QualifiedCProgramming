From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P064_1992F_valuable_cards_c_program.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.
Module Export ProgramPredicates := P064_1992F_valuable_cards_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as x))) =>
  (“ (2 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000))) ”
  &&  “ (Pre x values ) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), ((_ as n), (_ as x))) retval =>
  (“ (Spec x values retval ) ”
  &&  (IntArray.full a n values )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_uchar : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cells: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cells) ”
  &&  “ (((@Zlength Z) (values)) = cells) ”
  &&  (UCharArray.full ptr cells values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_int_split : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (count: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= count) ”
  &&  “ (count <= cap) ”
  &&  “ (((@Zlength Z) (values)) = count) ”
  &&  (IntArray.seg ptr 0 count values )
  **  (IntArray.undef_seg ptr count cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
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
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_uchar : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cells: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cells) ”
  &&  “ (cells <= INT_MAX) ”
  &&  “ (nmemb = cells) ”
  &&  “ (size = 1) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (UCharArray.full retval cells ((@repeat_Z Z) (0) (cells)) )))
  F.
End WithCEnv.
End calloc.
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
Definition free_uchar : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_uchar.
Definition free_int_split : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int_split.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_uchar : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_uchar.
End WithCEnv.
End calloc.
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
