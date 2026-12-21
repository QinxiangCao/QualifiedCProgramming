From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_lshift_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_lshift_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_lshift_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_lshift_c_program.ProgramArch.pointer_model}.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_up: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (n > 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up )
  **  (UIntArray.undef_seg up n (n + off ) )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up 0 off )
  **  (UIntArray.seg rp 0 n l_out )))
  F.
Definition inplace : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_up: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.full rp n l_out )))
  F.
Definition nonalias : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_up: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (rp <> up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.full rp n l_out )
  **  (UIntArray.full up n l_up )))
  F.
End WithCEnv.
End mpn_lshift.
End Specs.

Module FnPtrSpec.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_lshift_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_lshift_c_program.ProgramArch.pointer_model}.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.shifted.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.inplace.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.nonalias.
End WithCEnv.
End mpn_lshift.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_lshift_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_lshift_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
