From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1941 Require Export flappy_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1941.flappy_lib.
Module Export ProgramPredicates := flappy_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module flappy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
ALL (ls: (@list Z)),
ALL (hs: (@list Z)),
ALL (a0: (@list Z)),
ALL (b0: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as up), ((_ as down), ((_ as low), ((_ as high), ((_ as n), ((_ as m), ((_ as work_a), ((_ as work_b), ((_ as out_success), (_ as out_value)))))))))) =>
  (“ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0))) ”
  &&  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a0 )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)))
  (fun '((_ as up), ((_ as down), ((_ as low), ((_ as high), ((_ as n), ((_ as m), ((_ as work_a), ((_ as work_b), ((_ as out_success), (_ as out_value)))))))))) (_ : unit) =>
  (EX (a: (@list Z))  (b: (@list Z))  (success: Z)  (value: Z) ,
  “ (FlappySpec xs ys ls hs n m success value ) ”
  &&  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |-> success)
  **  ((out_value) # Int  |-> value)))
  F.
End WithCEnv.
End flappy.
Module flappy_step.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (lp: (@list Z)),
ALL (lc0: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as prev), ((_ as cur), ((_ as m), ((_ as up), ((_ as down), ((_ as low), (_ as high))))))) =>
  (“ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc0 0)) /\ ((Znth q lc0 0) <= 1000000000))) ”
  &&  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc0 )))
  (fun '((_ as prev), ((_ as cur), ((_ as m), ((_ as up), ((_ as down), ((_ as low), (_ as high))))))) retval =>
  (EX (lc: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high (m + 1 ) retval ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )))
  F.
End WithCEnv.
End flappy_step.
End Specs.

Module FnPtrSpec.
Module flappy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "flappy" ) ) Specs.flappy.default.
End WithCEnv.
End flappy.
Module flappy_step.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "flappy_step" ) ) Specs.flappy_step.default.
End WithCEnv.
End flappy_step.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
