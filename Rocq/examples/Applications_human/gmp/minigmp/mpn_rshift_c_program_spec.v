From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_rshift_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_rshift_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_rshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_rshift_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_rshift_c_program.ProgramArch.pointer_model}.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_up: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full rp (n + off ) l_up )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.seg rp 0 n l_out )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )))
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
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (0) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_up)) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.full rp n l_out )))
  F.
End WithCEnv.
End mpn_rshift.
End Specs.

Module FnPtrSpec.
Module mpn_rshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_rshift_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_rshift_c_program.ProgramArch.pointer_model}.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_rshift" ) ) Specs.mpn_rshift.shifted.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_rshift" ) ) Specs.mpn_rshift.inplace.
End WithCEnv.
End mpn_rshift.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_rshift_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_rshift_c_program.ProgramArch.pointer_model}.
Definition mpn_rshift_sig : FuncSig := ([ * u32;  * u32; i32; u32], u32)%ctype.

Definition mpn_rshift_shifted : naive_C_Rules.Spec mpn_rshift_sig :=
  fun F =>
ALL (l_up: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full rp (n + off ) l_up )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.seg rp 0 n l_out )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )))
  F.

Definition mpn_rshift_inplace : naive_C_Rules.Spec mpn_rshift_sig :=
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
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (0) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_up)) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.full rp n l_out )))
  F.

End NamedFunctionSpecs.
