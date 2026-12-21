From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1082 Require Export congruence_equation_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1082.congruence_equation_lib.
Module Export ProgramPredicates := congruence_equation_c_program.RecordPredicates(naive_C_Rules).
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
  (fun '((_ as a), (_ as b)) =>
  (“ (2 <= a) ”
  &&  “ (a <= 2000000000) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 2000000000) ”
  &&  “ ((Zgcd (a) (b)) = 1) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (LeastPositiveInverse a b retval ) ”
  &&  emp))
  F.
End WithCEnv.
End modular_inverse.
Module modular_product.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as value), ((_ as multiplier), (_ as modulus))) =>
  (“ (1 <= modulus) ”
  &&  “ (modulus <= INT_MAX) ”
  &&  “ (0 <= value) ”
  &&  “ (value < modulus) ”
  &&  “ (0 <= multiplier) ”
  &&  “ (multiplier <= INT_MAX) ”
  &&  emp))
  (fun '((_ as value), ((_ as multiplier), (_ as modulus))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (retval = ((value * multiplier ) % ( modulus ) )) ”
  &&  emp))
  F.
End WithCEnv.
End modular_product.
End Specs.

Module FnPtrSpec.
Module modular_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_inverse" ) ) Specs.modular_inverse.default.
End WithCEnv.
End modular_inverse.
Module modular_product.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_product" ) ) Specs.modular_product.default.
End WithCEnv.
End modular_product.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
