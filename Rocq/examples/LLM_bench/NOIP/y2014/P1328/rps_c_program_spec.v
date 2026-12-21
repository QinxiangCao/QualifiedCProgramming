From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1328 Require Export rps_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1328.rps_lib.
Module Export ProgramPredicates := rps_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module rps.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (la: (@list Z)),
ALL (lb: (@list Z)),
HoareFun ([ * i32; i32;  * i32; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as a), ((_ as na), ((_ as b), ((_ as nb), ((_ as n), ((_ as out_a), (_ as out_b))))))) =>
  (“ (RPSPre n la lb ) ”
  &&  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)))
  (fun '((_ as a), ((_ as na), ((_ as b), ((_ as nb), ((_ as n), ((_ as out_a), (_ as out_b))))))) (_ : unit) =>
  (EX (sa: Z)  (sb: Z) ,
  “ (RPSSpec n la lb sa sb ) ”
  &&  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |-> sa)
  **  ((out_b) # Int  |-> sb)))
  F.
End WithCEnv.
End rps.
Module rps_win.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 4) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 4) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (RPSPoint (x) (y))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  emp))
  F.
End WithCEnv.
End rps_win.
End Specs.

Module FnPtrSpec.
Module rps.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rps" ) ) Specs.rps.default.
End WithCEnv.
End rps.
Module rps_win.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rps_win" ) ) Specs.rps_win.default.
End WithCEnv.
End rps_win.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
