From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_submul_1_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_submul_1_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_submul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_rp: (@list Z)),
ALL (l_up: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full rp n l_rp )
  **  (UIntArray.full up n l_up )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) retval =>
  (EX (l_out: (@list Z))  (val_out: Z) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_out)) = val_out) ”
  &&  “ ((val_out - (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_rp)) - ((list_to_Z (UINT_MOD) (l_up)) * vl ) )) ”
  &&  (UIntArray.full rp n l_out )
  **  (UIntArray.full up n l_up )))
  F.
End WithCEnv.
End mpn_submul_1.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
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
Module mpn_submul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_submul_1" ) ) Specs.mpn_submul_1.default.
End WithCEnv.
End mpn_submul_1.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End WithCEnv.
End gmp_umul_ppmm.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_submul_1_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
