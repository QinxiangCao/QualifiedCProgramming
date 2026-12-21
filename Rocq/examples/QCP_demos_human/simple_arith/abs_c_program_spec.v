From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human.simple_arith Require Export abs_c_program.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.stdlib_h_program_spec.
Import naive_C_Rules.
Module Export ProgramPredicates := abs_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.QCP_demos_human.simple_arith.stdlib_h_program_spec.Specs.abs.default.
End WithCEnv.
End abs.
End Specs.

Module FnPtrSpec.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.QCP_demos_human.simple_arith.stdlib_h_program_spec.FnPtrSpec.abs.default.
End WithCEnv.
End abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
