From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.climbing_stairs Require Export climbing_stairs_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib.
Module Export ProgramPredicates := climbing_stairs_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module climbStairs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun n =>
  (“ (1 <= n) ”
  &&  “ (n <= 45) ”
  &&  emp))
  (fun n retval =>
  (“ (ClimbingStairsCount n retval ) ”
  &&  emp))
  F.
End WithCEnv.
End climbStairs.
End Specs.

Module FnPtrSpec.
Module climbStairs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "climbStairs" ) ) Specs.climbStairs.default.
End WithCEnv.
End climbStairs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
