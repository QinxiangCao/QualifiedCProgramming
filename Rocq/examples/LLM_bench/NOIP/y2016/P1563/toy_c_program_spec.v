From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1563 Require Export toy_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1563.toy_lib.
Module Export ProgramPredicates := toy_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module toy_puzzle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (faces: (@list Z)),
ALL (turns: (@list Z)),
ALL (lengths: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as orientation), ((_ as direction), (_ as distance))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )))
  (fun '((_ as n), ((_ as m), ((_ as orientation), ((_ as direction), (_ as distance))))) retval =>
  (“ (Spec n faces turns lengths m retval ) ”
  &&  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )))
  F.
End WithCEnv.
End toy_puzzle.
End Specs.

Module FnPtrSpec.
Module toy_puzzle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "toy_puzzle" ) ) Specs.toy_puzzle.default.
End WithCEnv.
End toy_puzzle.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
