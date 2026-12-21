From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_div_qr_2_preinv_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_div_qr_2_preinv_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_div_qr_2_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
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
Definition bare : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (nn0: Z),
ALL (inv0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) =>
(orp
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn >= 2) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp <> 0) ”
  &&  (UIntArray.undef_full qp (nn - 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 2 d_orig ))
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn >= 2) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 2 d_orig ))))
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) (_ : unit) =>
(orp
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
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.seg np0 0 2 l_rem )
  **  (UIntArray.seg np0 2 nn0 l_tail )
  **  (store_div_inverse inv0 2 d_orig ))
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = (nn0 - 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = 2) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - 2 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 (nn0 - 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 2 l_rem_2 )
  **  (UIntArray.seg np0 2 nn0 l_tail_2 )
  **  (store_div_inverse inv0 2 d_orig ))))
  F.
End WithCEnv.
End mpn_div_qr_2_preinv.
Module gmp_udiv_qr_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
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
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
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
End Specs.

Module FnPtrSpec.
Module mpn_div_qr_2_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_2_preinv" ) ) Specs.mpn_div_qr_2_preinv.optional.
Definition bare : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_2_preinv" ) ) Specs.mpn_div_qr_2_preinv.bare.
End WithCEnv.
End mpn_div_qr_2_preinv.
Module gmp_udiv_qr_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qr_3by2" ) ) Specs.gmp_udiv_qr_3by2.default.
End WithCEnv.
End gmp_udiv_qr_3by2.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.nonalias.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.inplace.
End WithCEnv.
End mpn_lshift.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_2_preinv_c_program.ProgramArch.pointer_model}.
Definition mpn_div_qr_2_preinv_sig : FuncSig := ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype.

Definition mpn_div_qr_2_preinv_optional : naive_C_Rules.Spec mpn_div_qr_2_preinv_sig :=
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

Definition mpn_div_qr_2_preinv_bare : naive_C_Rules.Spec mpn_div_qr_2_preinv_sig :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (nn0: Z),
ALL (inv0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], void)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) =>
(orp
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn >= 2) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp <> 0) ”
  &&  (UIntArray.undef_full qp (nn - 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 2 d_orig ))
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn >= 2) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 2 d_orig ))))
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) (_ : unit) =>
(orp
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
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.seg np0 0 2 l_rem )
  **  (UIntArray.seg np0 2 nn0 l_tail )
  **  (store_div_inverse inv0 2 d_orig ))
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = (nn0 - 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = 2) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - 2 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 (nn0 - 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 2 l_rem_2 )
  **  (UIntArray.seg np0 2 nn0 l_tail_2 )
  **  (store_div_inverse inv0 2 d_orig ))))
  F.

End NamedFunctionSpecs.
