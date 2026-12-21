From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P062_1729F_kirei_and_the_linear_function_c_program.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib.
Module Export ProgramPredicates := P062_1729F_kirei_and_the_linear_function_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited ((Z * Z) * Z)),
ALL (_ : Inhabited (Z * Z)),
ALL (text: (@list Z)),
ALL (qs: (@list ((Z * Z) * Z))),
ALL (ql_data: (@list Z)),
ALL (qr_data: (@list Z)),
ALL (qk_data: (@list Z)),
HoareFun ([ * i8; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as s), ((_ as w), ((_ as m), ((_ as ql), ((_ as qr), ((_ as qk), ((_ as out1), (_ as out2)))))))) =>
  (“ (2 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= w) ”
  &&  “ (w < ((@Zlength Z) (text))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (qs))) ”
  &&  “ (((@Zlength Z) (ql_data)) = m) ”
  &&  “ (((@Zlength Z) (qr_data)) = m) ”
  &&  “ (((@Zlength Z) (qk_data)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((Znth i ql_data 0) = (ztriple_1 ((Znth i qs inhabitant)))) /\ ((Znth i qr_data 0) = (ztriple_2 ((Znth i qs inhabitant))))) /\ ((Znth i qk_data 0) = (ztriple_3 ((Znth i qs inhabitant))))) /\ (1 <= (Znth i ql_data 0))) /\ ((Znth i ql_data 0) <= (Znth i qr_data 0))) /\ ((Znth i qr_data 0) <= ((@Zlength Z) (text)))) /\ (0 <= (Znth i qk_data 0))) /\ ((Znth i qk_data 0) < 9))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full ql m ql_data )
  **  (IntArray.full qr m qr_data )
  **  (IntArray.full qk m qk_data )
  **  (IntArray.undef_full out1 m )
  **  (IntArray.undef_full out2 m )))
  (fun '((_ as s), ((_ as w), ((_ as m), ((_ as ql), ((_ as qr), ((_ as qk), ((_ as out1), (_ as out2)))))))) (_ : unit) =>
  (EX (out: (@list (Z * Z)))  (out1_data: (@list Z))  (out2_data: (@list Z)) ,
  “ (Spec w text qs out ) ”
  &&  “ (((@Zlength (Z * Z)) (out)) = m) ”
  &&  “ (((@Zlength Z) (out1_data)) = m) ”
  &&  “ (((@Zlength Z) (out2_data)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i out1_data 0) = ((@fst Z Z) ((Znth i out inhabitant)))) /\ ((Znth i out2_data 0) = ((@snd Z Z) ((Znth i out inhabitant)))))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full ql m ql_data )
  **  (IntArray.full qr m qr_data )
  **  (IntArray.full qk m qk_data )
  **  (IntArray.full out1 m out1_data )
  **  (IntArray.full out2 m out2_data )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void], void)%ctype :=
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
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= nmemb) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval nmemb ((@repeat_Z Z) (0) (nmemb)) )))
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
Definition default : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.default.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.default.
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
