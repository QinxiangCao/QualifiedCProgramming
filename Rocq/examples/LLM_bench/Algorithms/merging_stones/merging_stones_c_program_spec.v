From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.merging_stones Require Export merging_stones_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_lib.
Module Export ProgramPredicates := merging_stones_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mergingStones.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (stones_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as stones), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (stones_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) stones_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) stones_l ) ”
  &&  (IntArray.full stones n stones_l )))
  (fun '((_ as stones), (_ as n)) retval =>
  (“ (StoneMinimumCost stones_l retval ) ”
  &&  (IntArray.full stones n stones_l )))
  F.
End WithCEnv.
End mergingStones.
End Specs.

Module FnPtrSpec.
Module mergingStones.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mergingStones" ) ) Specs.mergingStones.default.
End WithCEnv.
End mergingStones.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
