From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_gcd_11_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_gcd_11_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_gcd_11.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32; u32], u32)%ctype :=
  fun F =>
HoareFun ([u32; u32], u32)%ctype
  (fun '((_ as u), (_ as v)) =>
  (“ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ ((u + v ) > 0) ”
  &&  emp))
  (fun '((_ as u), (_ as v)) retval =>
  (“ (retval = (Zgcd (u) (v))) ”
  &&  emp))
  F.
End WithCEnv.
End mpn_gcd_11.
Module gmp_ctz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (EX (odd: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (x = (odd * (Z.pow (2) (retval)) )) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_ctz.
Module gmp_clz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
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
Module mpn_gcd_11.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_gcd_11" ) ) Specs.mpn_gcd_11.default.
End WithCEnv.
End mpn_gcd_11.
Module gmp_ctz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_ctz" ) ) Specs.gmp_ctz.default.
End WithCEnv.
End gmp_ctz.
Module gmp_clz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End WithCEnv.
End gmp_clz.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_gcd_11_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
