From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1096 Require Export P1096_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1096.P1096_lib.
Module Export ProgramPredicates := P1096_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_double_hanoi_moves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as n), (_ as digits)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  (IntArray.undef_full digits 61 )))
  (fun '((_ as n), (_ as digits)) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (MinimumDoubleHanoiMoves n result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) result ) ”
  &&  (IntArray.full digits 61 result )))
  F.
End WithCEnv.
End count_double_hanoi_moves.
End Specs.

Module FnPtrSpec.
Module count_double_hanoi_moves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_double_hanoi_moves" ) ) Specs.count_double_hanoi_moves.default.
End WithCEnv.
End count_double_hanoi_moves.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
