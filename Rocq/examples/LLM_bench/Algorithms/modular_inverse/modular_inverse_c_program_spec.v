From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.modular_inverse Require Export modular_inverse_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_inverse.modular_inverse_lib.
Module Export ProgramPredicates := modular_inverse_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module modular_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as modulus)) =>
  (“ (1 < modulus) ”
  &&  “ (0 < a) ”
  &&  “ (a < modulus) ”
  &&  “ ((Zgcd (a) (modulus)) = 1) ”
  &&  emp))
  (fun '((_ as a), (_ as modulus)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (ModularInverse a modulus retval ) ”
  &&  emp))
  F.
End WithCEnv.
End modular_inverse.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.
End WithCEnv.
End exgcd.
End Specs.

Module FnPtrSpec.
Module modular_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_inverse" ) ) Specs.modular_inverse.default.
End WithCEnv.
End modular_inverse.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.default.
End WithCEnv.
End exgcd.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
