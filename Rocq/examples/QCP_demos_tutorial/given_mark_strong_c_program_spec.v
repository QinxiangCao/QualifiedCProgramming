From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export given_mark_strong_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := given_mark_strong_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module given_from_of_two_marked_calls.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], i32)%ctype :=
  fun F =>
HoareFun ([], i32)%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (first_u: Z)  (second_u: Z) ,
  “ (first_u >= 2) ”
  &&  “ (second_u >= 2) ”
  &&  “ (retval = ((Z.shiftl 1 first_u) + (Z.shiftl 1 second_u) )) ”
  &&  emp))
  F.
End WithCEnv.
End given_from_of_two_marked_calls.
Module given_of_marked_call.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], i32)%ctype :=
  fun F =>
HoareFun ([], i32)%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (u: Z) ,
  “ (retval = (Z.shiftl 1 u)) ”
  &&  “ (u >= 2) ”
  &&  emp))
  F.
End WithCEnv.
End given_of_marked_call.
Module bounded_power_of_two.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], i32)%ctype :=
  fun F =>
HoareFun ([], i32)%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (t: Z) ,
  “ (0 < t) ”
  &&  “ (t < 10) ”
  &&  “ (retval = (Z.shiftl 1 (t + 2 ))) ”
  &&  emp))
  F.
End WithCEnv.
End bounded_power_of_two.
End Specs.

Module FnPtrSpec.
Module given_from_of_two_marked_calls.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "given_from_of_two_marked_calls" ) ) Specs.given_from_of_two_marked_calls.default.
End WithCEnv.
End given_from_of_two_marked_calls.
Module given_of_marked_call.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "given_of_marked_call" ) ) Specs.given_of_marked_call.default.
End WithCEnv.
End given_of_marked_call.
Module bounded_power_of_two.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "bounded_power_of_two" ) ) Specs.bounded_power_of_two.default.
End WithCEnv.
End bounded_power_of_two.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
