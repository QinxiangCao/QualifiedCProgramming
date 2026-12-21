From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.modular_power Require Export modular_power_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_lib.
Module Export ProgramPredicates := modular_power_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module modular_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as modulus))) =>
  (“ (0 <= a) ”
  &&  “ (a < modulus) ”
  &&  “ (0 <= b) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 100000) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as modulus))) retval =>
  (“ (ModularPower a b modulus retval ) ”
  &&  emp))
  F.
End WithCEnv.
End modular_power.
End Specs.

Module FnPtrSpec.
Module modular_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_power" ) ) Specs.modular_power.default.
End WithCEnv.
End modular_power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
