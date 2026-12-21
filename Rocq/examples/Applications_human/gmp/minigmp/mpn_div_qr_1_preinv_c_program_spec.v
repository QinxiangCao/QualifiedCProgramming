From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_div_qr_1_preinv_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_div_qr_1_preinv_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_div_qr_1_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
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
Definition bare : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], u32)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (nn0: Z),
ALL (inv0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], u32)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) =>
(orp
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp <> 0) ”
  &&  “ (qp <> np) ”
  &&  (UIntArray.undef_full qp nn )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig ))
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig ))))
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) retval =>
(orp
  (EX (l_q: (@list Z))  (qv: Z) ,
  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig ))
  (EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig) ”
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig ))))
  F.
End WithCEnv.
End mpn_div_qr_1_preinv.
Module gmp_udiv_qrnnd_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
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
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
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
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (len: Z),
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as old), (_ as size)) =>
  ((mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len size )))
  (fun '((_ as old), (_ as size)) (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * u32)%ctype :=
  fun F =>
HoareFun ([i32],  * u32)%ctype
  (fun size =>
  (“ (size >= 0) ”
  &&  emp))
  (fun size retval =>
  ((UIntArray.undef_full retval size )))
  F.
End WithCEnv.
End gmp_alloc_limbs.
End Specs.

Module FnPtrSpec.
Module mpn_div_qr_1_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition optional : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_1_preinv" ) ) Specs.mpn_div_qr_1_preinv.optional.
Definition bare : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_1_preinv" ) ) Specs.mpn_div_qr_1_preinv.bare.
End WithCEnv.
End mpn_div_qr_1_preinv.
Module gmp_udiv_qrnnd_preinv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qrnnd_preinv" ) ) Specs.gmp_udiv_qrnnd_preinv.default.
End WithCEnv.
End gmp_udiv_qrnnd_preinv.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.nonalias.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.inplace.
End WithCEnv.
End mpn_lshift.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_free_limbs" ) ) Specs.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_1_preinv_c_program.ProgramArch.pointer_model}.
Definition mpn_div_qr_1_preinv_sig : FuncSig := ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], u32)%ctype.

Definition mpn_div_qr_1_preinv_optional : naive_C_Rules.Spec mpn_div_qr_1_preinv_sig :=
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

Definition mpn_div_qr_1_preinv_bare : naive_C_Rules.Spec mpn_div_qr_1_preinv_sig :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (nn0: Z),
ALL (inv0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * struct "gmp_div_inverse"], u32)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) =>
(orp
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp <> 0) ”
  &&  “ (qp <> np) ”
  &&  (UIntArray.undef_full qp nn )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig ))
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig ))))
  (fun '((_ as qp), ((_ as np), ((_ as nn), (_ as inv)))) retval =>
(orp
  (EX (l_q: (@list Z))  (qv: Z) ,
  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig ))
  (EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig) ”
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig ))))
  F.

End NamedFunctionSpecs.
