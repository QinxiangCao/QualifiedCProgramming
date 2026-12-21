From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export gmp_udiv_qrnnd_preinv_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := gmp_udiv_qrnnd_preinv_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module gmp_udiv_qrnnd_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32; u32; u32], void)%ctype
  (fun '((_ as q), ((_ as r), ((_ as nh), ((_ as nl), ((_ as d), (_ as di)))))) =>
  (“ (0 <= nh) ”
  &&  “ (nh < d) ”
  &&  “ (0 <= nl) ”
  &&  “ (nl <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= di) ”
  &&  “ (di <= UINT_MAX) ”
  &&  “ (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)))
  (fun '((_ as q), ((_ as r), ((_ as nh), ((_ as nl), ((_ as d), (_ as di)))))) (_ : unit) =>
  (EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)))
  F.
End WithCEnv.
End gmp_udiv_qrnnd_preinv.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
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
Module gmp_udiv_qrnnd_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qrnnd_preinv" ) ) Specs.gmp_udiv_qrnnd_preinv.default.
End WithCEnv.
End gmp_udiv_qrnnd_preinv.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End WithCEnv.
End gmp_umul_ppmm.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_udiv_qrnnd_preinv_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
