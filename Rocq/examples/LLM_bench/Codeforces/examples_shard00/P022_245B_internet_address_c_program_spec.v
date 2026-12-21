From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P022_245B_internet_address_c_program.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.
Module Export ProgramPredicates := P022_245B_internet_address_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], void)%ctype :=
  fun F =>
ALL (plain: (@list Z)),
HoareFun ([ * i8;  * i8], void)%ctype
  (fun '((_ as s), (_ as out)) =>
  (“ (1 <= ((@Zlength Z) (plain))) ”
  &&  “ (((@Zlength Z) (plain)) <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122))) ”
  &&  “ (Pre plain ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )))
  (fun '((_ as s), (_ as out)) (_ : unit) =>
  (EX (address: (@list Z)) ,
  “ (Spec plain address ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (address)) + 1 ) ((@app Z) (address) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (address)) + 1 ) 72 )))
  F.
End WithCEnv.
End solver.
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
