From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_div_qr_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_div_qr_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_n_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (r0 = n0) ”
  &&  “ (n0 <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r0 = n0) ”
  &&  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z_read0 n0 rv )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )))
  F.
Definition r_eq_n : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (r0 = n0) ”
  &&  “ (n0 <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r0 = n0) ”
  &&  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z n0 rv )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )))
  F.
Definition nonalias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (old_r: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )
  **  (optional_store_Z r0 old_r )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )
  **  (optional_store_Z r0 rv )))
  F.
End WithCEnv.
End mpz_div_qr.
Module mpn_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (qp0: Z),
ALL (np0: Z),
ALL (dp0: Z),
ALL (nn0: Z),
ALL (dn0: Z),
ALL (l_np: (@list Z)),
ALL (d_orig: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], void)%ctype
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as dp), (_ as dn))))) =>
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (dp0 = dp) ”
  &&  “ (nn0 = nn) ”
  &&  “ (dn0 = dn) ”
  &&  “ (dn > 0) ”
  &&  “ (dn <= nn) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  (optional_q_undef qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (mpd_store_Z_compact UINT_MOD dp d_orig dn )))
  (fun '((_ as qp), ((_ as np), ((_ as nn), ((_ as dp), (_ as dn))))) (_ : unit) =>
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
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )))
  F.
End WithCEnv.
End mpn_div_qr.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition read0 : naive_C_Rules.Spec ([ * u32; i32], i32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32; i32], i32)%ctype
  (fun '((_ as xp), (_ as n)) =>
  (“ (n > 0) ”
  &&  (mpd_store_Z UINT_MOD xp val n )))
  (fun '((_ as xp), (_ as n)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  (mpd_store_Z_compact_read0 xp val retval )
  **  (UIntArray.undef_seg xp (Zmax (retval) (1)) n )))
  F.
Definition plain : naive_C_Rules.Spec ([ * u32; i32], i32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32; i32], i32)%ctype
  (fun '((_ as xp), (_ as n)) =>
  (“ (0 <= n) ”
  &&  (mpd_store_Z UINT_MOD xp val n )))
  (fun '((_ as xp), (_ as n)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val retval )
  **  (UIntArray.undef_seg xp retval n )))
  F.
End WithCEnv.
End mpn_normalized_size.
Module mpz_sub_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (b0: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za - b0 ) )))
  F.
End WithCEnv.
End mpz_sub_ui.
Module mpz_add_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (b0: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za + b0 ) )))
  F.
End WithCEnv.
End mpz_add_ui.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za - zb ) )
  **  (store_Z b zb )))
  F.
Definition nonalias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )))
  F.
End WithCEnv.
End mpz_sub.
Module mpz_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za + zb ) )
  **  (store_Z b zb )))
  F.
Definition nonalias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n + m ) )))
  F.
End WithCEnv.
End mpz_add.
Module mpz_set_si.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (x0: Z),
HoareFun ([ * struct "__mpz_struct"; i32], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (“ (x = x0) ”
  &&  (store_Z r old )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r x0 )))
  F.
End WithCEnv.
End mpz_set_si.
Module mpz_set_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (x0: Z),
HoareFun ([ * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (“ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  (store_Z r old )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r x0 )))
  F.
End WithCEnv.
End mpz_set_ui.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  F.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop z )
  **  (store_Z op z )))
  F.
End WithCEnv.
End mpz_set.
Module mpz_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition u_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z_read0 u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z_read0 v n )))
  F.
Definition plain : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z v n )))
  F.
End WithCEnv.
End mpz_swap.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End WithCEnv.
End mpz_clear.
Module mpz_init_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r z )
  **  (store_Z x z )))
  F.
End WithCEnv.
End mpz_init_set.
Module mpz_init2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u64], void)%ctype :=
  fun F =>
ALL (alloc: Z),
HoareFun ([ * struct "__mpz_struct"; u64], void)%ctype
  (fun '((_ as x), (_ as bits)) =>
  (“ (bits = (alloc * 32 )) ”
  &&  “ (alloc > 0) ”
  &&  “ (alloc <= INT_MAX) ”
  &&  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun '((_ as x), (_ as bits)) (_ : unit) =>
  (EX (ptr: Z)  (x__mp_size: Z) ,
  “ (ptr <> 0) ”
  &&  “ (x__mp_size = 0) ”
  &&  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> alloc)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> x__mp_size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_full ptr alloc )))
  F.
End WithCEnv.
End mpz_init2.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_mpz_struct.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_mpz_struct.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_abs.
End Specs.

Module FnPtrSpec.
Module mpz_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_n_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.r_eq_n_read0.
Definition r_eq_n : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.r_eq_n.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.nonalias.
End WithCEnv.
End mpz_div_qr.
Module mpn_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr" ) ) Specs.mpn_div_qr.default.
End WithCEnv.
End mpn_div_qr.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition read0 : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.read0.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.plain.
End WithCEnv.
End mpn_normalized_size.
Module mpz_sub_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_sub_ui" ) ) Specs.mpz_sub_ui.r_eq_a.
End WithCEnv.
End mpz_sub_ui.
Module mpz_add_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add_ui" ) ) Specs.mpz_add_ui.r_eq_a.
End WithCEnv.
End mpz_add_ui.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.r_eq_a.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.nonalias.
End WithCEnv.
End mpz_sub.
Module mpz_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.r_eq_a.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.nonalias.
End WithCEnv.
End mpz_add.
Module mpz_set_si.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_si" ) ) Specs.mpz_set_si.default.
End WithCEnv.
End mpz_set_si.
Module mpz_set_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End WithCEnv.
End mpz_set_ui.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.eq.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End WithCEnv.
End mpz_set.
Module mpz_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition u_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.u_read0.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.plain.
End WithCEnv.
End mpz_swap.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpz_init_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init_set" ) ) Specs.mpz_init_set.default.
End WithCEnv.
End mpz_init_set.
Module mpz_init2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init2" ) ) Specs.mpz_init2.default.
End WithCEnv.
End mpz_init2.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End WithCEnv.
End free_mpz_struct.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End WithCEnv.
End malloc_mpz_struct.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_div_qr_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
