From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1031 Require Export p1031_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib.
Module Export ProgramPredicates := p1031_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module min_moves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (cards: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  “ (Z.divide n (sum (cards)) ) ”
  &&  (IntArray.full a n cards )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (MinimumCardMoves cards retval ) ”
  &&  (IntArray.full a n cards )))
  F.
End WithCEnv.
End min_moves.
End Specs.

Module FnPtrSpec.
Module min_moves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "min_moves" ) ) Specs.min_moves.default.
End WithCEnv.
End min_moves.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
