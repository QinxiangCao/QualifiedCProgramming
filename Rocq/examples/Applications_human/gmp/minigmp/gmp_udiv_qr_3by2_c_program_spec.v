From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export gmp_udiv_qr_3by2_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := gmp_udiv_qr_3by2_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module gmp_udiv_qr_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; u32; u32; u32; u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32;  * u32; u32; u32; u32; u32; u32; u32], void)%ctype
  (fun '((_ as q), ((_ as r1), ((_ as r0), ((_ as n2), ((_ as n1), ((_ as n0), ((_ as d1), ((_ as d0), (_ as dinv))))))))) =>
  (“ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)))
  (fun '((_ as q), ((_ as r1), ((_ as r0), ((_ as n2), ((_ as n1), ((_ as n0), ((_ as d1), ((_ as d0), (_ as dinv))))))))) (_ : unit) =>
  (EX (qv: Z)  (rv1: Z)  (rv0: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv1) ”
  &&  “ (rv1 <= UINT_MAX) ”
  &&  “ (0 <= rv0) ”
  &&  “ (rv0 <= UINT_MAX) ”
  &&  “ (((rv1 * UINT_MOD ) + rv0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qv * ((d1 * UINT_MOD ) + d0 ) ) + (rv1 * UINT_MOD ) ) + rv0 )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r1) # UInt  |-> rv1)
  **  ((r0) # UInt  |-> rv0)))
  F.
End WithCEnv.
End gmp_udiv_qr_3by2.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32], void)%ctype
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) =>
  (((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)))
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) (_ : unit) =>
  (EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)))
  F.
End WithCEnv.
End gmp_umul_ppmm.
End Specs.

Module FnPtrSpec.
Module gmp_udiv_qr_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qr_3by2" ) ) Specs.gmp_udiv_qr_3by2.default.
End WithCEnv.
End gmp_udiv_qr_3by2.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End WithCEnv.
End gmp_umul_ppmm.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qr_3by2_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
