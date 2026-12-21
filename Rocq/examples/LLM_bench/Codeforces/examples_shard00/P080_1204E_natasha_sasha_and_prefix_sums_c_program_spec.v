From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P080_1204E_natasha_sasha_and_prefix_sums_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib.
Module Export ProgramPredicates := P080_1204E_natasha_sasha_and_prefix_sums_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32], i64)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module modpow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as e)) =>
  (“ (0 <= a) ”
  &&  “ (a < 998244853) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 998244853) ”
  &&  emp))
  (fun '((_ as a), (_ as e)) retval =>
  (“ (retval = ((Z.pow (a) (e)) % ( 998244853 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244853) ”
  &&  emp))
  F.
End WithCEnv.
End modpow.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void], void)%ctype :=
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
Definition default : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= nmemb) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval nmemb ((@repeat_Z Z) (0) (nmemb)) )))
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
Module modpow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modpow" ) ) Specs.modpow.default.
End WithCEnv.
End modpow.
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
