From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_mul_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_mul_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (l_src: (@list Z)),
ALL (l_vp: (@list Z)),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as un), ((_ as vp), (_ as vn))))) =>
  (“ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  (UIntArray.undef_full rp (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )))
  (fun '((_ as rp), ((_ as up), ((_ as un), ((_ as vp), (_ as vn))))) retval =>
  (EX (l_out: (@list Z))  (val_out: Z) ,
  “ (((@Zlength Z) (l_out)) = (un + vn )) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_out)) = val_out) ”
  &&  “ (val_out = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (l_vp)) )) ”
  &&  (UIntArray.full rp (un + vn ) l_out )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )))
  F.
End WithCEnv.
End mpn_mul.
Module mpn_addmul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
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
  &&  “ ((val_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_rp)) + ((list_to_Z (UINT_MOD) (l_up)) * vl ) )) ”
  &&  (UIntArray.full rp n l_out )
  **  (UIntArray.full up n l_up )))
  F.
End WithCEnv.
End mpn_addmul_1.
Module mpn_mul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) retval =>
  (EX (l': (@list Z))  (val': Z) ,
  “ (((@Zlength Z) (l')) = n) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.full rp n l' )))
  F.
End WithCEnv.
End mpn_mul_1.
End Specs.

Module FnPtrSpec.
Module mpn_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_mul" ) ) Specs.mpn_mul.default.
End WithCEnv.
End mpn_mul.
Module mpn_addmul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_addmul_1" ) ) Specs.mpn_addmul_1.default.
End WithCEnv.
End mpn_addmul_1.
Module mpn_mul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_mul_1" ) ) Specs.mpn_mul_1.default.
End WithCEnv.
End mpn_mul_1.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_mul_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
