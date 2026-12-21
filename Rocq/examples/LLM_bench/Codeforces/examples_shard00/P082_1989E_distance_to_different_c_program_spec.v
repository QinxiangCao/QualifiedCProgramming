From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P082_1989E_distance_to_different_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_lib.
Module Export ProgramPredicates := P082_1989E_distance_to_different_c_program.RecordPredicates(naive_C_Rules).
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
  (fun '((_ as n), (_ as k)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  emp))
  (fun '((_ as n), (_ as k)) retval =>
  (“ (Spec n k retval ) ”
  &&  emp))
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
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
