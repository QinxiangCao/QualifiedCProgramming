From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1076 Require Export treasure_hunt_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1076.treasure_hunt_lib.
Module Export ProgramPredicates := treasure_hunt_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module treasure_hunt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (ss: (@list (@list Z))),
ALL (xs: (@list (@list Z))),
HoareFun ([i32; i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as stairs), ((_ as signs), (_ as start))))) =>
  (“ (0 <= start) ”
  &&  “ (start < m) ”
  &&  “ (TreasureBuilding n m ss xs ) ”
  &&  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )))
  (fun '((_ as n), ((_ as m), ((_ as stairs), ((_ as signs), (_ as start))))) retval =>
  (EX (endpoint: Z) ,
  “ (TreasureJourney ss xs m start n endpoint retval ) ”
  &&  (IntArray2.full stairs n m ss )
  **  (IntArray2.full signs n m xs )))
  F.
End WithCEnv.
End treasure_hunt.
End Specs.

Module FnPtrSpec.
Module treasure_hunt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "treasure_hunt" ) ) Specs.treasure_hunt.default.
End WithCEnv.
End treasure_hunt.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
