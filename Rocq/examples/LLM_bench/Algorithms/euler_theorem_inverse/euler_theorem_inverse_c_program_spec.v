From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.euler_theorem_inverse Require Export euler_theorem_inverse_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.euler_theorem_inverse.euler_theorem_inverse_lib.
Module Export ProgramPredicates := euler_theorem_inverse_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module euler_theorem_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as value), (_ as modulus)) =>
  (“ (0 < value) ”
  &&  “ (value < modulus) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ ((Zgcd (value) (modulus)) = 1) ”
  &&  emp))
  (fun '((_ as value), (_ as modulus)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (EulerTheoremInverse value modulus retval ) ”
  &&  emp))
  F.
End WithCEnv.
End euler_theorem_inverse.
Module modular_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as base), ((_ as exponent), (_ as modulus))) =>
  (“ (0 <= base) ”
  &&  “ (base < modulus) ”
  &&  “ (0 <= exponent) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  emp))
  (fun '((_ as base), ((_ as exponent), (_ as modulus))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (ModularPower base exponent modulus retval ) ”
  &&  emp))
  F.
End WithCEnv.
End modular_power.
Module euler_phi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun value =>
  (“ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  emp))
  (fun value retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= value) ”
  &&  “ (EulerPhi value retval ) ”
  &&  emp))
  F.
End WithCEnv.
End euler_phi.
End Specs.

Module FnPtrSpec.
Module euler_theorem_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "euler_theorem_inverse" ) ) Specs.euler_theorem_inverse.default.
End WithCEnv.
End euler_theorem_inverse.
Module modular_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_power" ) ) Specs.modular_power.default.
End WithCEnv.
End modular_power.
Module euler_phi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "euler_phi" ) ) Specs.euler_phi.default.
End WithCEnv.
End euler_phi.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
