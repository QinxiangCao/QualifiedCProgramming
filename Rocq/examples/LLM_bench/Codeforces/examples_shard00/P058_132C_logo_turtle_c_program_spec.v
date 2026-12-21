From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P058_132C_logo_turtle_c_program.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_lib.
Module Export ProgramPredicates := P058_132C_logo_turtle_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (commands: (@list Z)),
HoareFun ([ * i8; i32], i32)%ctype
  (fun '((_ as s), (_ as changes)) =>
  (“ (1 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (changes = n) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), (_ as changes)) retval =>
  (“ (Spec n commands retval ) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_uchar : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (cells: Z)  (values: (@list Z)) ,
  (UCharArray.full ptr cells values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition abs_logo_position : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun value =>
  (“ (INT_MIN < value) ”
  &&  “ (value <= INT_MAX) ”
  &&  emp))
  (fun value retval =>
(orp
  (“ (0 <= value) ”
  &&  “ (retval = value) ”
  &&  emp)
  (“ (value < 0) ”
  &&  “ (retval = (-value)) ”
  &&  emp)))
  F.
End WithCEnv.
End abs.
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
Definition memset_uchar_zero : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype :=
  fun F =>
ALL (old: (@list Z)),
HoareFun ([ * i8; i32; i32],  * i8)%ctype
  (fun '((_ as s), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (old)) = n) ”
  &&  (UCharArray.full s n old )))
  (fun '((_ as s), ((_ as c), (_ as n))) retval =>
  (“ (retval = s) ”
  &&  (UCharArray.full s n ((@repeat_Z Z) (0) (n)) )))
  F.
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
Definition strlen_logo_commands : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8], i32)%ctype
  (fun s =>
  (“ (0 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) < INT_MAX) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> (((Znth i text 0) = 70) \/ ((Znth i text 0) = 84))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
  F.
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
End WithCEnv.
End free.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition abs_logo_position : Assertion :=
  func_ptr_spec ( &( "abs" ) ) Specs.abs.abs_logo_position.
End WithCEnv.
End abs.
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
Definition memset_uchar_zero : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.memset_uchar_zero.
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
Definition strlen_logo_commands : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.strlen_logo_commands.
Definition default : Assertion := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.FnPtrSpec.strlen.default.
End WithCEnv.
End strlen.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
