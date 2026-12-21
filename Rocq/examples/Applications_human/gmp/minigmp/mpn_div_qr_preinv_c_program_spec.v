From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_div_qr_preinv_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_div_qr_preinv_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_div_qr_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (dp0: Z),
ALL (inv0: Z),
ALL (nn0: Z),
ALL (dn0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as dp), ((_ as dn), (_ as inv)))))) =>
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (dp0 = dp) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn0 = nn) ”
  &&  “ (dn0 = dn) ”
  &&  “ (dn > 0) ”
  &&  “ (dn <= nn) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  (optional_q_undef qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (store_preinv_divisor dp inv dn d_orig )))
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as dp), ((_ as dn), (_ as inv)))))) (_ : unit) =>
  (EX (l_q: (@list Z))  (l_rem: (@list Z))  (l_tail: (@list Z))  (qv: Z)  (rv: Z) ,
  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) = rv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv )) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv0 dn0 d_orig )))
  F.
End WithCEnv.
End mpn_div_qr_preinv.
Module mpn_div_qr_pi1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32;  * u32; i32; u32], void)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (dp0: Z),
ALL (nn0: Z),
ALL (dn0: Z),
ALL (n1_orig: Z),
ALL (l_np: (@list Z)),
ALL (l_dp: (@list Z)),
ALL (dval: Z),
HoareFun ([ * u32;  * u32; i32; u32;  * u32; i32; u32], void)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as n1), ((_ as dp), ((_ as dn), (_ as dinv))))))) =>
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (dp0 = dp) ”
  &&  “ (nn0 = nn) ”
  &&  “ (dn0 = dn) ”
  &&  “ (n1_orig = n1) ”
  &&  “ (dn > 2) ”
  &&  “ (dn <= nn) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = dval) ”
  &&  “ (0 < dval) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= ((@Znth Z) ((dn - 1 )) (l_dp) (0))) ”
  &&  “ (((@Znth Z) ((dn - 1 )) (l_dp) (0)) <= UINT_MAX) ”
  &&  “ (0 <= ((@Znth Z) ((dn - 2 )) (l_dp) (0))) ”
  &&  “ (((@Znth Z) ((dn - 2 )) (l_dp) (0)) <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * ((@Znth Z) ((dn - 1 )) (l_dp) (0)) ) + ((@Znth Z) ((dn - 2 )) (l_dp) (0)) ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * ((@Znth Z) ((dn - 1 )) (l_dp) (0)) ) + ((@Znth Z) ((dn - 2 )) (l_dp) (0)) ) )) ”
  &&  “ (((n1 * (Z.pow (UINT_MOD) (nn)) ) + (list_to_Z (UINT_MOD) (l_np)) ) < (dval * (Z.pow (UINT_MOD) (((nn - dn ) + 1 ))) )) ”
  &&  (optional_q_undef qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (UIntArray.full dp dn l_dp )))
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as n1), ((_ as dp), ((_ as dn), (_ as dinv))))))) (_ : unit) =>
  (EX (l_q: (@list Z))  (l_rem: (@list Z))  (l_tail: (@list Z))  (qv: Z)  (rv: Z) ,
  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) = rv) ”
  &&  “ (((n1_orig * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_np)) ) = ((qv * dval ) + rv )) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < dval) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (UIntArray.full dp0 dn0 l_dp )))
  F.
End WithCEnv.
End mpn_div_qr_pi1.
Module mpn_rshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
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
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpn_lshift.
Module mpn_div_qr_2_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (nn0: Z),
ALL (inv0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) =>
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn >= 2) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  (optional_q_undef qp (nn - 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 2 d_orig )))
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) (_ : unit) =>
  (EX (l_q: (@list Z))  (l_rem: (@list Z))  (l_tail: (@list Z))  (qv: Z)  (rv: Z) ,
  “ (((@Zlength Z) (l_q)) = (nn0 - 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = 2) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - 2 )) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) = rv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv )) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d_orig) ”
  &&  (optional_q_full qp0 (nn0 - 1 ) l_q )
  **  (UIntArray.seg np0 0 2 l_rem )
  **  (UIntArray.seg np0 2 nn0 l_tail )
  **  (store_div_inverse inv0 2 d_orig )))
  F.
End WithCEnv.
End mpn_div_qr_2_preinv.
Module mpn_div_qr_1_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], u32)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (nn0: Z),
ALL (inv0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], u32)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) =>
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  (optional_q_undef qp nn )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig )))
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) retval =>
  (EX (l_q: (@list Z))  (qv: Z) ,
  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig) ”
  &&  (optional_q_full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig )))
  F.
End WithCEnv.
End mpn_div_qr_1_preinv.
End Specs.

Module FnPtrSpec.
Module mpn_div_qr_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_preinv" ) ) Specs.mpn_div_qr_preinv.default.
End WithCEnv.
End mpn_div_qr_preinv.
Module mpn_div_qr_pi1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_pi1" ) ) Specs.mpn_div_qr_pi1.optional.
End WithCEnv.
End mpn_div_qr_pi1.
Module mpn_rshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_rshift" ) ) Specs.mpn_rshift.inplace.
End WithCEnv.
End mpn_rshift.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.inplace.
End WithCEnv.
End mpn_lshift.
Module mpn_div_qr_2_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_2_preinv" ) ) Specs.mpn_div_qr_2_preinv.optional.
End WithCEnv.
End mpn_div_qr_2_preinv.
Module mpn_div_qr_1_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_1_preinv" ) ) Specs.mpn_div_qr_1_preinv.optional.
End WithCEnv.
End mpn_div_qr_1_preinv.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_preinv_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
