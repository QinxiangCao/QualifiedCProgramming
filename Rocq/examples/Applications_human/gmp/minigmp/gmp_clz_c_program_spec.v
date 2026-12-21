From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export gmp_clz_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := gmp_clz_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module gmp_clz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_clz_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_clz_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (x * (Z.pow (2) (retval)) )) ”
  &&  “ ((x * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_clz.
End Specs.

Module FnPtrSpec.
Module gmp_clz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_clz_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_clz_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End WithCEnv.
End gmp_clz.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_clz_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_clz_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
