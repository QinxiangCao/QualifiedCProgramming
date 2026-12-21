From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1057 Require Export ballgame_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1057.ballgame_lib.
Module Export ProgramPredicates := ballgame_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module ball_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as current), (_ as next)))) =>
  (“ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  (IntArray.undef_full current n )
  **  (IntArray.undef_full next n )))
  (fun '((_ as n), ((_ as m), ((_ as current), (_ as next)))) retval =>
  (EX (a: (@list Z)) ,
  “ (retval = (BallCount (n) (m) (0))) ”
  &&  (IntArray.full current n a )
  **  (IntArray.undef_full next n )))
  F.
End WithCEnv.
End ball_game.
End Specs.

Module FnPtrSpec.
Module ball_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ball_game" ) ) Specs.ball_game.default.
End WithCEnv.
End ball_game.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
