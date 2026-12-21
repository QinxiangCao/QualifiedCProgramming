From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P093_1750F_majority_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_lib.
Module Export ProgramPredicates := P093_1750F_majority_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i64], i64)%ctype :=
  fun F =>
HoareFun ([i32; i64], i64)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (count: Z),
ALL (cells: (@list (@option Z))),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= count) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = count) ”
  &&  (Int64Array.mixed_full ptr count cells )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (count: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= count) ”
  &&  “ (size = (count * 8 )) ”
  &&  emp))
  (fun size retval =>
  ((Int64Array.undef_full retval count )))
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
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.default.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.default.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
