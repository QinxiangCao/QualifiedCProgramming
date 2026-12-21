From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export available_c_program.
Require Import SimpleC.EE.stdlib.glibc.available_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.two_way_dynamic_lib.
Module Export ProgramPredicates := available_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module available.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u64; u64; u64], i32)%ctype := SimpleC.EE.stdlib.glibc.available_h_program_spec.Specs.available.default.
End WithCEnv.
End available.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64], u64)%ctype := SimpleC.EE.stdlib.glibc.available_h_program_spec.Specs.__strnlen.default.
End WithCEnv.
End __strnlen.
End Specs.

Module FnPtrSpec.
Module available.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.stdlib.glibc.available_h_program_spec.FnPtrSpec.available.default.
End WithCEnv.
End available.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.stdlib.glibc.available_h_program_spec.FnPtrSpec.__strnlen.default.
End WithCEnv.
End __strnlen.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
