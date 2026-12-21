From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_div_qr_pi1_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_div_qr_pi1_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_div_qr_pi1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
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
Definition bare : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32;  * u32; i32; u32], void)%ctype :=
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
(orp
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
  &&  “ (qp <> 0) ”
  &&  (UIntArray.undef_full qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (UIntArray.full dp dn l_dp ))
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
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np )
  **  (UIntArray.full dp dn l_dp ))))
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as n1), ((_ as dp), ((_ as dn), (_ as dinv))))))) (_ : unit) =>
(orp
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
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (UIntArray.full dp0 dn0 l_dp ))
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ (((n1_orig * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_np)) ) = ((qv_2 * dval ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < dval) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (UIntArray.full dp0 dn0 l_dp ))))
  F.
End WithCEnv.
End mpn_div_qr_pi1.
Module mpn_add_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  F.
End WithCEnv.
End mpn_add_n.
Module mpn_submul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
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
Module gmp_udiv_qr_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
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
End Specs.

Module FnPtrSpec.
Module mpn_div_qr_pi1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Definition optional : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_pi1" ) ) Specs.mpn_div_qr_pi1.optional.
Definition bare : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_pi1" ) ) Specs.mpn_div_qr_pi1.bare.
End WithCEnv.
End mpn_div_qr_pi1.
Module mpn_add_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_add_n" ) ) Specs.mpn_add_n.rp_eq_ap.
End WithCEnv.
End mpn_add_n.
Module mpn_submul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_submul_1" ) ) Specs.mpn_submul_1.default.
End WithCEnv.
End mpn_submul_1.
Module gmp_udiv_qr_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qr_3by2" ) ) Specs.gmp_udiv_qr_3by2.default.
End WithCEnv.
End gmp_udiv_qr_3by2.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_pi1_c_program.ProgramArch.pointer_model}.
Definition mpn_div_qr_pi1_sig : FuncSig := ([ * u32;  * u32; i32; u32;  * u32; i32; u32], void)%ctype.

Definition mpn_div_qr_pi1_optional : naive_C_Rules.Spec mpn_div_qr_pi1_sig :=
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

Definition mpn_div_qr_pi1_bare : naive_C_Rules.Spec mpn_div_qr_pi1_sig :=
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
(orp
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
  &&  “ (qp <> 0) ”
  &&  (UIntArray.undef_full qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (UIntArray.full dp dn l_dp ))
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
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np )
  **  (UIntArray.full dp dn l_dp ))))
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as n1), ((_ as dp), ((_ as dn), (_ as dinv))))))) (_ : unit) =>
(orp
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
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (UIntArray.full dp0 dn0 l_dp ))
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ (((n1_orig * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_np)) ) = ((qv_2 * dval ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < dval) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (UIntArray.full dp0 dn0 l_dp ))))
  F.

End NamedFunctionSpecs.
