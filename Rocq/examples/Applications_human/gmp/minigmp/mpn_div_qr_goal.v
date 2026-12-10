From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_div_qr.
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
End mpn_div_qr.
Module mpn_div_qr_preinv.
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
End mpn_div_qr_preinv.
Module mpn_div_qr_invert.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse";  * u32; i32], void)%ctype :=
  fun F =>
ALL (d: Z),
HoareFun ([ * struct "gmp_div_inverse";  * u32; i32], void)%ctype
  (fun '((_ as inv), ((_ as dp), (_ as dn))) =>
  (“ (dn > 0) ”
  &&  “ (dn <= INT_MAX) ”
  &&  (mpd_store_Z_compact UINT_MOD dp d dn )
  **  (div_inverse_slot inv )))
  (fun '((_ as inv), ((_ as dp), (_ as dn))) (_ : unit) =>
  ((mpd_store_Z_compact UINT_MOD dp d dn )
  **  (store_div_inverse inv dn d )))
  F.
End mpn_div_qr_invert.
Module mpn_lshift.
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
End mpn_lshift.
Module free_gmp_div_inverse.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "gmp_div_inverse"], void)%ctype
  (fun inv =>
  ((div_inverse_slot inv )))
  (fun inv (_ : unit) =>
  (TT && emp ))
  F.
End free_gmp_div_inverse.
Module malloc_gmp_div_inverse.
Definition default : naive_C_Rules.Spec ([],  * struct "gmp_div_inverse")%ctype :=
  fun F =>
HoareFun ([],  * struct "gmp_div_inverse")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  (div_inverse_slot retval )))
  F.
End malloc_gmp_div_inverse.
Module gmp_free_limbs.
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
End gmp_free_limbs.
Module gmp_alloc_limbs.
Definition pos : naive_C_Rules.Spec ([i32],  * u32)%ctype :=
  fun F =>
HoareFun ([i32],  * u32)%ctype
  (fun size =>
  (“ (size > 0) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (UIntArray.undef_full retval size )))
  F.
Definition nonneg : naive_C_Rules.Spec ([i32],  * u32)%ctype :=
  fun F =>
HoareFun ([i32],  * u32)%ctype
  (fun size =>
  (“ (size >= 0) ”
  &&  emp))
  (fun size retval =>
  ((UIntArray.undef_full retval size )))
  F.
End gmp_alloc_limbs.
End Specs.

Module FnPtrSpec.
Module mpn_div_qr.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr" ) ) Specs.mpn_div_qr.default.
End mpn_div_qr.
Module mpn_div_qr_preinv.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_preinv" ) ) Specs.mpn_div_qr_preinv.default.
End mpn_div_qr_preinv.
Module mpn_div_qr_invert.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_invert" ) ) Specs.mpn_div_qr_invert.default.
End mpn_div_qr_invert.
Module mpn_lshift.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.nonalias.
End mpn_lshift.
Module free_gmp_div_inverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_gmp_div_inverse" ) ) Specs.free_gmp_div_inverse.default.
End free_gmp_div_inverse.
Module malloc_gmp_div_inverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_gmp_div_inverse" ) ) Specs.malloc_gmp_div_inverse.default.
End malloc_gmp_div_inverse.
Module gmp_free_limbs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_free_limbs" ) ) Specs.gmp_free_limbs.default.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Definition pos : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.pos.
Definition nonneg : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.nonneg.
End gmp_alloc_limbs.
End FnPtrSpec.

(*----- Function mpn_div_qr -----*)

Definition mpn_div_qr_safety_wit_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (dp: Z) (dn: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (qp0 = qp)) (PreH3 : (np0 = np)) (PreH4 : (dp0 = dp)) (PreH5 : (nn0 = nn)) (PreH6 : (dn0 = dn)) (PreH7 : (dn > 0)) (PreH8 : (dn <= nn)) (PreH9 : (nn <= INT_MAX)) (PreH10 : (((@Zlength Z) (l_np)) = nn)) (PreH11 : (list_within_bound UINT_MOD l_np )),
  (div_inverse_slot retval )
  **  ((( &( "tp" ) )) # Ptr  |->_)
  **  ((( &( "inv" ) )) # Ptr  |-> retval)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "dn" ) )) # Int  |-> dn)
  **  (optional_q_undef qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (mpd_store_Z_compact UINT_MOD dp d_orig dn )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_safety_wit_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp = 0)) (PreH3 : (dn0 > 0)) (PreH4 : (dn0 <= nn0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (((@Zlength Z) (l_np)) = nn0)) (PreH7 : (list_within_bound UINT_MOD l_np )) (PreH8 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH9 : (dn0 = 1)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpn_div_qr_safety_wit_3 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp = 0)) (PreH3 : (dn0 > 0)) (PreH4 : (dn0 <= nn0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (((@Zlength Z) (l_np)) = nn0)) (PreH7 : (list_within_bound UINT_MOD l_np )) (PreH8 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH9 : (dn0 <> 1)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpn_div_qr_safety_wit_4 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dn0 > 2)) (PreH2 : (dp0 = dp)) (PreH3 : (tp = 0)) (PreH4 : (dn0 > 0)) (PreH5 : (dn0 <= nn0)) (PreH6 : (nn0 <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn0)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH10 : (dn0 = 1)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ False ”
.

Definition mpn_div_qr_safety_wit_5 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dn0 > 2)) (PreH2 : (dp0 = dp)) (PreH3 : (tp = 0)) (PreH4 : (dn0 > 0)) (PreH5 : (dn0 <= nn0)) (PreH6 : (nn0 <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn0)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH10 : (dn0 <> 1)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_safety_wit_6 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp <> 0)) (PreH18 : (dp_2 = tp)) (PreH19 : (dn0 > 2)) (PreH20 : (tp = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "dp" ) )) # Ptr  |-> dp_2)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
|--
  “ False ”
.

Definition mpn_div_qr_safety_wit_7 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (shift = 0)) (PreH19 : (tp <> 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  “ False ”
.

Definition mpn_div_qr_safety_wit_8 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (dn0 <= 2)) (PreH19 : (tp <> 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  “ False ”
.

Definition mpn_div_qr_entail_wit_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (dp: Z) (dn: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (qp0 = qp)) (PreH3 : (np0 = np)) (PreH4 : (dp0 = dp)) (PreH5 : (nn0 = nn)) (PreH6 : (dn0 = dn)) (PreH7 : (dn > 0)) (PreH8 : (dn <= nn)) (PreH9 : (nn <= INT_MAX)) (PreH10 : (((@Zlength Z) (l_np)) = nn)) (PreH11 : (list_within_bound UINT_MOD l_np )),
  (div_inverse_slot retval )
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "dn" ) )) # Int  |-> dn)
  **  (optional_q_undef qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (mpd_store_Z_compact UINT_MOD dp d_orig dn )
|--
  “ (dp0 = dp) ”
  &&  “ (0 = 0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot retval )
.

Definition mpn_div_qr_entail_wit_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp = 0)) (PreH3 : (dn0 > 0)) (PreH4 : (dn0 <= nn0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (((@Zlength Z) (l_np)) = nn0)) (PreH7 : (list_within_bound UINT_MOD l_np )),
  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_div_inverse inv dn0 d_orig )
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
|--
  (EX (shift: Z)  (d1: Z)  (d0: Z)  (di: Z) ,
  “ (dp0 = dp) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (dn0 = 1) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di))
  ||
  (EX (shift: Z)  (d1: Z)  (d0: Z)  (di: Z) ,
  “ (dp0 = dp) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (dn0 <> 1) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di))
.

Definition mpn_div_qr_entail_wit_3 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (shift > 0)) (PreH3 : (dn0 > 2)) (PreH4 : (dp0 = dp)) (PreH5 : (tp = 0)) (PreH6 : (dn0 > 0)) (PreH7 : (dn0 <= nn0)) (PreH8 : (nn0 <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_np)) = nn0)) (PreH10 : (list_within_bound UINT_MOD l_np )) (PreH11 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH12 : (dn0 <> 1)),
  (UIntArray.undef_full retval dn0 )
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z)  (l_dp: (@list Z)) ,
  “ (dp0 = dp) ”
  &&  “ (retval <> 0) ”
  &&  “ (dn0 > 2) ”
  &&  “ (1 <= shift_2) ”
  &&  “ (shift_2 < 32) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = d_orig) ”
  &&  “ ((last (l_dp) (1)) >= 1) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.undef_full retval dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di_2)
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (shift > 0)) (PreH3 : (dn0 > 2)) (PreH4 : (dp0 = dp)) (PreH5 : (tp = 0)) (PreH6 : (dn0 > 0)) (PreH7 : (dn0 <= nn0)) (PreH8 : (nn0 <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_np)) = nn0)) (PreH10 : (list_within_bound UINT_MOD l_np )) (PreH11 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH12 : (dn0 <> 1)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
|--
  EX (l_dp: (@list Z)) ,
  “ (dp0 = dp) ”
  &&  “ (retval <> 0) ”
  &&  “ (dn0 > 2) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = d_orig) ”
  &&  “ ((last (l_dp) (1)) >= 1) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full dp0 dn0 l_dp )
).

Definition mpn_div_qr_entail_wit_4 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = dn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) ))) (PreH4 : (dp0 = dp)) (PreH5 : (tp <> 0)) (PreH6 : (dn0 > 2)) (PreH7 : (1 <= shift)) (PreH8 : (shift < 32)) (PreH9 : (dn0 <= nn0)) (PreH10 : (nn0 <= INT_MAX)) (PreH11 : (((@Zlength Z) (l_np)) = nn0)) (PreH12 : (((@Zlength Z) (l_dp)) = dn0)) (PreH13 : (list_within_bound UINT_MOD l_np )) (PreH14 : (list_within_bound UINT_MOD l_dp )) (PreH15 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH16 : ((last (l_dp) (1)) >= 1)) (PreH17 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  (UIntArray.full tp dn0 l_out )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
|--
  “ (0 = 0) ”
  &&  “ (di <= UINT_MAX) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (shift <= UINT_MAX) ”
  &&  “ (di >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (shift >= 0) ”
  &&  “ (dn0 <= INT_MAX) ”
  &&  “ (dn0 >= INT_MIN) ”
  &&  “ (nn0 >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l_out)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) )) ”
  &&  “ (dp0 = dp) ”
  &&  “ (tp <> 0) ”
  &&  “ (dn0 > 2) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = d_orig) ”
  &&  “ ((last (l_dp) (1)) >= 1) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full tp dn0 l_out )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
) \/
(
forall (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (di <= UINT_MAX)) (PreH3 : (d0 <= UINT_MAX)) (PreH4 : (d1 <= UINT_MAX)) (PreH5 : (shift <= UINT_MAX)) (PreH6 : (retval >= 0)) (PreH7 : (di >= 0)) (PreH8 : (d0 >= 0)) (PreH9 : (d1 >= 0)) (PreH10 : (shift >= 0)) (PreH11 : (dn0 <= INT_MAX)) (PreH12 : (dn0 >= INT_MIN)) (PreH13 : (nn0 >= INT_MIN)) (PreH14 : (((@Zlength Z) (l_out)) = dn0)) (PreH15 : (list_within_bound UINT_MOD l_out )) (PreH16 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) ))) (PreH17 : (dp0 = dp)) (PreH18 : (tp <> 0)) (PreH19 : (dn0 > 2)) (PreH20 : (1 <= shift)) (PreH21 : (shift < 32)) (PreH22 : (dn0 <= nn0)) (PreH23 : (nn0 <= INT_MAX)) (PreH24 : (((@Zlength Z) (l_np)) = nn0)) (PreH25 : (((@Zlength Z) (l_dp)) = dn0)) (PreH26 : (list_within_bound UINT_MOD l_np )) (PreH27 : (list_within_bound UINT_MOD l_dp )) (PreH28 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH29 : ((last (l_dp) (1)) >= 1)) (PreH30 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  TT && emp 
|--
  “ (retval = 0) ”
  &&  emp
).

Definition mpn_div_qr_entail_wit_4_split_goal_1 :=
forall (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (di <= UINT_MAX)) (PreH3 : (d0 <= UINT_MAX)) (PreH4 : (d1 <= UINT_MAX)) (PreH5 : (shift <= UINT_MAX)) (PreH6 : (retval >= 0)) (PreH7 : (di >= 0)) (PreH8 : (d0 >= 0)) (PreH9 : (d1 >= 0)) (PreH10 : (shift >= 0)) (PreH11 : (dn0 <= INT_MAX)) (PreH12 : (dn0 >= INT_MIN)) (PreH13 : (nn0 >= INT_MIN)) (PreH14 : (((@Zlength Z) (l_out)) = dn0)) (PreH15 : (list_within_bound UINT_MOD l_out )) (PreH16 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) ))) (PreH17 : (dp0 = dp)) (PreH18 : (tp <> 0)) (PreH19 : (dn0 > 2)) (PreH20 : (1 <= shift)) (PreH21 : (shift < 32)) (PreH22 : (dn0 <= nn0)) (PreH23 : (nn0 <= INT_MAX)) (PreH24 : (((@Zlength Z) (l_np)) = nn0)) (PreH25 : (((@Zlength Z) (l_dp)) = dn0)) (PreH26 : (list_within_bound UINT_MOD l_np )) (PreH27 : (list_within_bound UINT_MOD l_dp )) (PreH28 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH29 : ((last (l_dp) (1)) >= 1)) (PreH30 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  (retval = 0)
.

Definition mpn_div_qr_entail_wit_5 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (0 = 0)) (PreH2 : (di <= UINT_MAX)) (PreH3 : (d0 <= UINT_MAX)) (PreH4 : (d1 <= UINT_MAX)) (PreH5 : (shift <= UINT_MAX)) (PreH6 : (di >= 0)) (PreH7 : (d0 >= 0)) (PreH8 : (d1 >= 0)) (PreH9 : (shift >= 0)) (PreH10 : (dn0 <= INT_MAX)) (PreH11 : (dn0 >= INT_MIN)) (PreH12 : (nn0 >= INT_MIN)) (PreH13 : (((@Zlength Z) (l_out)) = dn0)) (PreH14 : (list_within_bound UINT_MOD l_out )) (PreH15 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) ))) (PreH16 : (dp0 = dp)) (PreH17 : (tp <> 0)) (PreH18 : (dn0 > 2)) (PreH19 : (1 <= shift)) (PreH20 : (shift < 32)) (PreH21 : (dn0 <= nn0)) (PreH22 : (nn0 <= INT_MAX)) (PreH23 : (((@Zlength Z) (l_np)) = nn0)) (PreH24 : (((@Zlength Z) (l_dp)) = dn0)) (PreH25 : (list_within_bound UINT_MOD l_np )) (PreH26 : (list_within_bound UINT_MOD l_dp )) (PreH27 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH28 : ((last (l_dp) (1)) >= 1)) (PreH29 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full tp dn0 l_out )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z)  (l_dp_2: (@list Z))  (l_norm: (@list Z)) ,
  “ (dp0 = dp) ”
  &&  “ (tp <> 0) ”
  &&  “ (tp = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (1 <= shift_2) ”
  &&  “ (shift_2 < 32) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_dp_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_norm)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_dp_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_norm ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp_2)) = d_orig) ”
  &&  “ ((last (l_dp_2) (1)) >= 1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_norm)) = (d_orig * (Z.pow (2) (shift_2)) )) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp_2 )
  **  (UIntArray.full tp dn0 l_norm )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di_2)
  **  ((( &( "cy" ) )) # UInt  |->_)
) \/
(
forall (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (dn0 <= INT_MAX)) (PreH10 : (dn0 >= INT_MIN)) (PreH11 : (nn0 >= INT_MIN)) (PreH12 : (((@Zlength Z) (l_out)) = dn0)) (PreH13 : (list_within_bound UINT_MOD l_out )) (PreH14 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) ))) (PreH15 : (dp0 = dp)) (PreH16 : (tp <> 0)) (PreH17 : (dn0 > 2)) (PreH18 : (1 <= shift)) (PreH19 : (shift < 32)) (PreH20 : (dn0 <= nn0)) (PreH21 : (nn0 <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_np)) = nn0)) (PreH23 : (((@Zlength Z) (l_dp)) = dn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_dp )) (PreH26 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH27 : ((last (l_dp) (1)) >= 1)) (PreH28 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  TT && emp 
|--
  “ ((list_to_Z (UINT_MOD) (l_out)) = (d_orig * (Z.pow (2) (shift)) )) ”
  &&  emp
).

Definition mpn_div_qr_entail_wit_5_split_goal_1 :=
forall (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (dn0 <= INT_MAX)) (PreH10 : (dn0 >= INT_MIN)) (PreH11 : (nn0 >= INT_MIN)) (PreH12 : (((@Zlength Z) (l_out)) = dn0)) (PreH13 : (list_within_bound UINT_MOD l_out )) (PreH14 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (dn0)) ) ) = ((list_to_Z (UINT_MOD) (l_dp)) * (Z.pow (2) (shift)) ))) (PreH15 : (dp0 = dp)) (PreH16 : (tp <> 0)) (PreH17 : (dn0 > 2)) (PreH18 : (1 <= shift)) (PreH19 : (shift < 32)) (PreH20 : (dn0 <= nn0)) (PreH21 : (nn0 <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_np)) = nn0)) (PreH23 : (((@Zlength Z) (l_dp)) = dn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_dp )) (PreH26 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH27 : ((last (l_dp) (1)) >= 1)) (PreH28 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  ((list_to_Z (UINT_MOD) (l_out)) = (d_orig * (Z.pow (2) (shift)) ))
.

Definition mpn_div_qr_entail_wit_6_1 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (l_dp: (@list Z)) (l_norm: (@list Z)) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp <> 0)) (PreH3 : (dp_2 = tp)) (PreH4 : (dn0 > 2)) (PreH5 : (1 <= shift)) (PreH6 : (shift < 32)) (PreH7 : (dn0 <= nn0)) (PreH8 : (nn0 <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_np)) = nn0)) (PreH10 : (((@Zlength Z) (l_dp)) = dn0)) (PreH11 : (((@Zlength Z) (l_norm)) = dn0)) (PreH12 : (list_within_bound UINT_MOD l_np )) (PreH13 : (list_within_bound UINT_MOD l_dp )) (PreH14 : (list_within_bound UINT_MOD l_norm )) (PreH15 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH16 : ((last (l_dp) (1)) >= 1)) (PreH17 : ((list_to_Z (UINT_MOD) (l_norm)) = (d_orig * (Z.pow (2) (shift)) ))) (PreH18 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  ((( &( "dp" ) )) # Ptr  |-> dp_2)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.full dp_2 dn0 l_norm )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z)  (dp_3: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_3 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  ((( &( "dp" ) )) # Ptr  |-> dp_3)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_3 inv dn0 d_orig )
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (l_dp: (@list Z)) (l_norm: (@list Z)) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (dp0 = dp)) (PreH10 : (tp <> 0)) (PreH11 : (dp_2 = tp)) (PreH12 : (dn0 > 2)) (PreH13 : (1 <= shift)) (PreH14 : (shift < 32)) (PreH15 : (dn0 <= nn0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_dp)) = dn0)) (PreH19 : (((@Zlength Z) (l_norm)) = dn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_dp )) (PreH22 : (list_within_bound UINT_MOD l_norm )) (PreH23 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH24 : ((last (l_dp) (1)) >= 1)) (PreH25 : ((list_to_Z (UINT_MOD) (l_norm)) = (d_orig * (Z.pow (2) (shift)) ))) (PreH26 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.full dp_2 dn0 l_norm )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp_2 = tp) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dn0 > 2) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor tp inv dn0 d_orig )
).

Definition mpn_div_qr_entail_wit_6_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dn0 <= 2)) (PreH2 : (dp0 = dp)) (PreH3 : (tp = 0)) (PreH4 : (dn0 > 0)) (PreH5 : (dn0 <= nn0)) (PreH6 : (nn0 <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn0)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH10 : (dn0 <> 1)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  (EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift_2 = 0) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_6_3 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dn0 <= 2)) (PreH2 : (dp0 = dp)) (PreH3 : (tp = 0)) (PreH4 : (dn0 > 0)) (PreH5 : (dn0 <= nn0)) (PreH6 : (nn0 <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn0)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH10 : (dn0 = 1)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  (EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift_2 = 0) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_6_4 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (shift <= 0)) (PreH2 : (dn0 > 2)) (PreH3 : (dp0 = dp)) (PreH4 : (tp = 0)) (PreH5 : (dn0 > 0)) (PreH6 : (dn0 <= nn0)) (PreH7 : (nn0 <= INT_MAX)) (PreH8 : (((@Zlength Z) (l_np)) = nn0)) (PreH9 : (list_within_bound UINT_MOD l_np )) (PreH10 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH11 : (dn0 <> 1)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift_2 = 0) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (shift <= 0)) (PreH10 : (dn0 > 2)) (PreH11 : (dp0 = dp)) (PreH12 : (tp = 0)) (PreH13 : (dn0 > 0)) (PreH14 : (dn0 <= nn0)) (PreH15 : (nn0 <= INT_MAX)) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH19 : (dn0 <> 1)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig 0 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
).

Definition mpn_div_qr_entail_wit_7_1 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z)  (PreH1 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH2 : (((@Zlength Z) (l_rem)) = dn0)) (PreH3 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH4 : (list_within_bound UINT_MOD l_q )) (PreH5 : (list_within_bound UINT_MOD l_rem )) (PreH6 : (list_within_bound UINT_MOD l_tail )) (PreH7 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH8 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH9 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH10 : (0 <= rv)) (PreH11 : (rv < d_orig)) (PreH12 : (dp0 = dp)) (PreH13 : (dn0 > 0)) (PreH14 : (dn0 <= nn0)) (PreH15 : (nn0 <= INT_MAX)) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH19 : (tp <> 0)) (PreH20 : (dp_2 = tp)) (PreH21 : (dn0 > 2)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
  **  ((( &( "dp" ) )) # Ptr  |-> dp_2)
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z)  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z)  (dp_3: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_3 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  ((( &( "dp" ) )) # Ptr  |-> dp_3)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_3 inv dn0 d_orig )
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z)  (PreH1 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH2 : (((@Zlength Z) (l_rem)) = dn0)) (PreH3 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH4 : (list_within_bound UINT_MOD l_q )) (PreH5 : (list_within_bound UINT_MOD l_rem )) (PreH6 : (list_within_bound UINT_MOD l_tail )) (PreH7 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH8 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH9 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH10 : (0 <= rv)) (PreH11 : (rv < d_orig)) (PreH12 : (dp0 = dp)) (PreH13 : (dn0 > 0)) (PreH14 : (dn0 <= nn0)) (PreH15 : (nn0 <= INT_MAX)) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH19 : (tp <> 0)) (PreH20 : (dp_2 = tp)) (PreH21 : (dn0 > 2)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
|--
  EX (l_q_2: (@list Z))  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp_2 = tp) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (list_to_Z (UINT_MOD) (l_rem)) )) ”
  &&  “ (0 <= (list_to_Z (UINT_MOD) (l_rem))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) < d_orig) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dn0 > 2) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor tp inv dn0 d_orig )
).

Definition mpn_div_qr_entail_wit_7_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z)  (PreH1 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH2 : (((@Zlength Z) (l_rem)) = dn0)) (PreH3 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH4 : (list_within_bound UINT_MOD l_q )) (PreH5 : (list_within_bound UINT_MOD l_rem )) (PreH6 : (list_within_bound UINT_MOD l_tail )) (PreH7 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH8 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH9 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH10 : (0 <= rv)) (PreH11 : (rv < d_orig)) (PreH12 : (dp0 = dp)) (PreH13 : (dn0 > 0)) (PreH14 : (dn0 <= nn0)) (PreH15 : (nn0 <= INT_MAX)) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH19 : (tp = 0)) (PreH20 : (shift = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z)  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift_2 = 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z)  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_7_3 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z)  (PreH1 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH2 : (((@Zlength Z) (l_rem)) = dn0)) (PreH3 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH4 : (list_within_bound UINT_MOD l_q )) (PreH5 : (list_within_bound UINT_MOD l_rem )) (PreH6 : (list_within_bound UINT_MOD l_tail )) (PreH7 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH8 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH9 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH10 : (0 <= rv)) (PreH11 : (rv < d_orig)) (PreH12 : (dp0 = dp)) (PreH13 : (dn0 > 0)) (PreH14 : (dn0 <= nn0)) (PreH15 : (nn0 <= INT_MAX)) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH19 : (tp = 0)) (PreH20 : (dn0 <= 2)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z)  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift_2 = 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z)  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift_2 d1_2 d0_2 di_2 ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_8_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp <> 0)) (PreH18 : (dp_2 = tp)) (PreH19 : (dn0 > 2)) (PreH20 : (tp = 0)),
  ((( &( "dp" ) )) # Ptr  |-> dp_2)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
|--
  (“ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift = 0) ”
  &&  “ (tp = 0) ”
  &&  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (“ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  “ (tp = 0) ”
  &&  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_8_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (shift = 0)) (PreH19 : (tp = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  (“ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift = 0) ”
  &&  “ (tp = 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (“ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  “ (tp = 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_8_3 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (dn0 <= 2)) (PreH19 : (tp = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  (“ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift = 0) ”
  &&  “ (tp = 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
  ||
  (“ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  “ (tp = 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig ))
.

Definition mpn_div_qr_entail_wit_9_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp <> 0)) (PreH18 : (dp_2 = tp)) (PreH19 : (dn0 > 2)) (PreH20 : (tp <> 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
|--
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (tp <> 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
.

Definition mpn_div_qr_entail_wit_9_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (shift = 0)) (PreH19 : (tp <> 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp0 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (tp <> 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
.

Definition mpn_div_qr_entail_wit_9_3 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (dn0 <= 2)) (PreH19 : (tp <> 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp0 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (tp <> 0) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
.

Definition mpn_div_qr_entail_wit_10 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp <> 0)) (PreH18 : (dp_2 = tp)) (PreH19 : (dn0 > 2)) (PreH20 : (tp <> 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z)  (l_dp: (@list Z))  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z)  (norm_val: Z) ,
  “ (dp0 = dp) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = norm_val) ”
  &&  “ (is_compact_Z UINT_MOD norm_val dn0 ) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (mpd_store_Z_compact UINT_MOD tp norm_val dn0 )
  **  (UIntArray.undef_seg tp dn0 dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di_2)
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp <> 0)) (PreH18 : (dp_2 = tp)) (PreH19 : (dn0 > 2)) (PreH20 : (tp <> 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
|--
  EX (l_q_2: (@list Z))  (l_dp: (@list Z))  (shift_2: Z)  (d1_2: Z)  (d0_2: Z)  (di_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (list_to_Z (UINT_MOD) (l_rem)) )) ”
  &&  “ (0 <= (list_to_Z (UINT_MOD) (l_rem))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) < d_orig) ”
  &&  “ (is_compact_Z UINT_MOD (list_to_Z (UINT_MOD) (l_dp)) dn0 ) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (mpd_store_Z_compact UINT_MOD tp (list_to_Z (UINT_MOD) (l_dp)) dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di_2)
).

Definition mpn_div_qr_entail_wit_11_1 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (norm_val: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp <> 0)) (PreH3 : (dp_2 = tp)) (PreH4 : (dn0 > 2)) (PreH5 : (dn0 <= nn0)) (PreH6 : (nn0 <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH8 : (((@Zlength Z) (l_rem)) = dn0)) (PreH9 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH10 : (((@Zlength Z) (l_dp)) = dn0)) (PreH11 : (list_within_bound UINT_MOD l_q )) (PreH12 : (list_within_bound UINT_MOD l_rem )) (PreH13 : (list_within_bound UINT_MOD l_tail )) (PreH14 : (list_within_bound UINT_MOD l_dp )) (PreH15 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH16 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH17 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH18 : (0 <= rv)) (PreH19 : (rv < d_orig)) (PreH20 : ((list_to_Z (UINT_MOD) (l_dp)) = norm_val)) (PreH21 : (is_compact_Z UINT_MOD norm_val dn0 )),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (norm_val: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (dp0 = dp)) (PreH10 : (tp <> 0)) (PreH11 : (dp_2 = tp)) (PreH12 : (dn0 > 2)) (PreH13 : (dn0 <= nn0)) (PreH14 : (nn0 <= INT_MAX)) (PreH15 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH16 : (((@Zlength Z) (l_rem)) = dn0)) (PreH17 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH18 : (((@Zlength Z) (l_dp)) = dn0)) (PreH19 : (list_within_bound UINT_MOD l_q )) (PreH20 : (list_within_bound UINT_MOD l_rem )) (PreH21 : (list_within_bound UINT_MOD l_tail )) (PreH22 : (list_within_bound UINT_MOD l_dp )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH25 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH26 : (0 <= rv)) (PreH27 : (rv < d_orig)) (PreH28 : ((list_to_Z (UINT_MOD) (l_dp)) = norm_val)) (PreH29 : (is_compact_Z UINT_MOD norm_val dn0 )),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  EX (l_q_2: (@list Z)) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (list_to_Z (UINT_MOD) (l_rem)) )) ”
  &&  “ (0 <= (list_to_Z (UINT_MOD) (l_rem))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
).

Definition mpn_div_qr_entail_wit_11_2 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (shift = 0)) (PreH19 : (tp = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (shift = 0)) (PreH19 : (tp = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  EX (l_q_2: (@list Z)) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (list_to_Z (UINT_MOD) (l_rem)) )) ”
  &&  “ (0 <= (list_to_Z (UINT_MOD) (l_rem))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
).

Definition mpn_div_qr_entail_wit_11_3 :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (dn0 <= 2)) (PreH19 : (tp = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
) \/
(
forall (qp0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)) (PreH16 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH17 : (tp = 0)) (PreH18 : (dn0 <= 2)) (PreH19 : (tp = 0)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  EX (l_q_2: (@list Z)) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (list_to_Z (UINT_MOD) (l_rem)) )) ”
  &&  “ (0 <= (list_to_Z (UINT_MOD) (l_rem))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
).

Definition mpn_div_qr_entail_wit_12 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
.

Definition mpn_div_qr_return_wit_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
|--
  EX (l_q_2: (@list Z))  (l_rem_2: (@list Z))  (l_tail_2: (@list Z))  (qv_2: Z)  (rv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem_2)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail_2)) = (nn0 - dn0 )) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rem_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_tail_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem_2)) = rv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + rv_2 )) ”
  &&  “ (0 <= rv_2) ”
  &&  “ (rv_2 < d_orig) ”
  &&  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q_2 )
  **  (UIntArray.seg np0 0 dn0 l_rem_2 )
  **  (UIntArray.seg np0 dn0 nn0 l_tail_2 )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
.

Definition mpn_div_qr_partial_solve_wit_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (dp: Z) (dn: Z)  (PreH1 : (qp0 = qp)) (PreH2 : (np0 = np)) (PreH3 : (dp0 = dp)) (PreH4 : (nn0 = nn)) (PreH5 : (dn0 = dn)) (PreH6 : (dn > 0)) (PreH7 : (dn <= nn)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_np)) = nn)) (PreH10 : (list_within_bound UINT_MOD l_np )),
  (optional_q_undef qp ((nn - dn ) + 1 ) )
  **  (UIntArray.full np nn l_np )
  **  (mpd_store_Z_compact UINT_MOD dp d_orig dn )
|--
  “ (qp0 = qp) ”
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
  **  (mpd_store_Z_compact UINT_MOD dp d_orig dn )
.

Definition mpn_div_qr_partial_solve_wit_2 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp = 0)) (PreH3 : (dn0 > 0)) (PreH4 : (dn0 <= nn0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (((@Zlength Z) (l_np)) = nn0)) (PreH7 : (list_within_bound UINT_MOD l_np )),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
|--
  “ (dn0 > 0) ”
  &&  “ (dn0 <= INT_MAX) ”
  &&  “ (dp0 = dp) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
.

Definition mpn_div_qr_partial_solve_wit_3 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (shift > 0)) (PreH2 : (dn0 > 2)) (PreH3 : (dp0 = dp)) (PreH4 : (tp = 0)) (PreH5 : (dn0 > 0)) (PreH6 : (dn0 <= nn0)) (PreH7 : (nn0 <= INT_MAX)) (PreH8 : (((@Zlength Z) (l_np)) = nn0)) (PreH9 : (list_within_bound UINT_MOD l_np )) (PreH10 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH11 : (dn0 <> 1)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ (dn0 > 0) ”
  &&  “ (shift > 0) ”
  &&  “ (dn0 > 2) ”
  &&  “ (dp0 = dp) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (dn0 <> 1) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
.

Definition mpn_div_qr_partial_solve_wit_4_pure :=
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp <> 0)) (PreH3 : (dn0 > 2)) (PreH4 : (1 <= shift)) (PreH5 : (shift < 32)) (PreH6 : (dn0 <= nn0)) (PreH7 : (nn0 <= INT_MAX)) (PreH8 : (((@Zlength Z) (l_np)) = nn0)) (PreH9 : (((@Zlength Z) (l_dp)) = dn0)) (PreH10 : (list_within_bound UINT_MOD l_np )) (PreH11 : (list_within_bound UINT_MOD l_dp )) (PreH12 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH13 : ((last (l_dp) (1)) >= 1)) (PreH14 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.undef_full tp dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
  **  ((( &( "cy" ) )) # UInt  |->_)
|--
  “ (tp <> dp0) ”
) \/
(
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (dn0 <= INT_MAX)) (PreH10 : (dn0 >= INT_MIN)) (PreH11 : (nn0 >= INT_MIN)) (PreH12 : (dp0 = dp)) (PreH13 : (tp <> 0)) (PreH14 : (dn0 > 2)) (PreH15 : (1 <= shift)) (PreH16 : (shift < 32)) (PreH17 : (dn0 <= nn0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_dp)) = dn0)) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_dp )) (PreH23 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH24 : ((last (l_dp) (1)) >= 1)) (PreH25 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.undef_full tp dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
  **  ((( &( "cy" ) )) # UInt  |->_)
|--
  “ (tp <> dp0) ”
).

Definition mpn_div_qr_partial_solve_wit_4_pure_split_goal_1 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (di <= UINT_MAX)) (PreH2 : (d0 <= UINT_MAX)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (shift <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d0 >= 0)) (PreH7 : (d1 >= 0)) (PreH8 : (shift >= 0)) (PreH9 : (dn0 <= INT_MAX)) (PreH10 : (dn0 >= INT_MIN)) (PreH11 : (nn0 >= INT_MIN)) (PreH12 : (dp0 = dp)) (PreH13 : (tp <> 0)) (PreH14 : (dn0 > 2)) (PreH15 : (1 <= shift)) (PreH16 : (shift < 32)) (PreH17 : (dn0 <= nn0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_dp)) = dn0)) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_dp )) (PreH23 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH24 : ((last (l_dp) (1)) >= 1)) (PreH25 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "dp" ) )) # Ptr  |-> dp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "dn" ) )) # Int  |-> dn0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.undef_full tp dn0 )
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
  **  ((( &( "cy" ) )) # UInt  |->_)
|--
  “ (tp <> dp0) ”
.

Definition mpn_div_qr_partial_solve_wit_4_aux :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp <> 0)) (PreH3 : (dn0 > 2)) (PreH4 : (1 <= shift)) (PreH5 : (shift < 32)) (PreH6 : (dn0 <= nn0)) (PreH7 : (nn0 <= INT_MAX)) (PreH8 : (((@Zlength Z) (l_np)) = nn0)) (PreH9 : (((@Zlength Z) (l_dp)) = dn0)) (PreH10 : (list_within_bound UINT_MOD l_np )) (PreH11 : (list_within_bound UINT_MOD l_dp )) (PreH12 : ((list_to_Z (UINT_MOD) (l_dp)) = d_orig)) (PreH13 : ((last (l_dp) (1)) >= 1)) (PreH14 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (UIntArray.undef_full tp dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ (tp <> dp0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= INT_MAX) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ (dp0 = dp) ”
  &&  “ (tp <> 0) ”
  &&  “ (dn0 > 2) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = d_orig) ”
  &&  “ ((last (l_dp) (1)) >= 1) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  (UIntArray.undef_full tp dn0 )
  **  (UIntArray.full dp0 dn0 l_dp )
  **  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
.

Definition mpn_div_qr_partial_solve_wit_4 := mpn_div_qr_partial_solve_wit_4_pure -> mpn_div_qr_partial_solve_wit_4_aux.

Definition mpn_div_qr_partial_solve_wit_5 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_np)) = nn0)) (PreH6 : (list_within_bound UINT_MOD l_np )) (PreH7 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH8 : (tp <> 0)) (PreH9 : (dp_2 = tp)) (PreH10 : (dn0 > 2)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
|--
  “ (qp0 = qp0) ”
  &&  “ (np0 = np0) ”
  &&  “ (dp_2 = dp_2) ”
  &&  “ (inv = inv) ”
  &&  “ (nn0 = nn0) ”
  &&  “ (dn0 = dn0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp_2 inv dn0 d_orig )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
.

Definition mpn_div_qr_partial_solve_wit_6 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_np)) = nn0)) (PreH6 : (list_within_bound UINT_MOD l_np )) (PreH7 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH8 : (tp = 0)) (PreH9 : (shift = 0)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  “ (qp0 = qp0) ”
  &&  “ (np0 = np0) ”
  &&  “ (dp0 = dp0) ”
  &&  “ (inv = inv) ”
  &&  “ (nn0 = nn0) ”
  &&  “ (dn0 = dn0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (shift = 0) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
.

Definition mpn_div_qr_partial_solve_wit_7 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_np)) = nn0)) (PreH6 : (list_within_bound UINT_MOD l_np )) (PreH7 : (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di )) (PreH8 : (tp = 0)) (PreH9 : (dn0 <= 2)),
  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
|--
  “ (qp0 = qp0) ”
  &&  “ (np0 = np0) ”
  &&  “ (dp0 = dp0) ”
  &&  “ (inv = inv) ”
  &&  “ (nn0 = nn0) ”
  &&  “ (dn0 = dn0) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (gmp_div_inverse_valid dn0 d_orig shift d1 d0 di ) ”
  &&  “ (tp = 0) ”
  &&  “ (dn0 <= 2) ”
  &&  (optional_q_undef qp0 ((nn0 - dn0 ) + 1 ) )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_preinv_divisor dp0 inv dn0 d_orig )
.

Definition mpn_div_qr_partial_solve_wit_8 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (norm_val: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (l_dp: (@list Z)) (shift: Z) (d1: Z) (d0: Z) (di: Z) (tp: Z) (dp_2: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (tp <> 0)) (PreH3 : (dp_2 = tp)) (PreH4 : (dn0 > 2)) (PreH5 : (dn0 <= nn0)) (PreH6 : (nn0 <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH8 : (((@Zlength Z) (l_rem)) = dn0)) (PreH9 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH10 : (((@Zlength Z) (l_dp)) = dn0)) (PreH11 : (list_within_bound UINT_MOD l_q )) (PreH12 : (list_within_bound UINT_MOD l_rem )) (PreH13 : (list_within_bound UINT_MOD l_tail )) (PreH14 : (list_within_bound UINT_MOD l_dp )) (PreH15 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH16 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH17 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH18 : (0 <= rv)) (PreH19 : (rv < d_orig)) (PreH20 : ((list_to_Z (UINT_MOD) (l_dp)) = norm_val)) (PreH21 : (is_compact_Z UINT_MOD norm_val dn0 )),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (mpd_store_Z_compact UINT_MOD tp norm_val dn0 )
  **  (UIntArray.undef_seg tp dn0 dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
|--
  “ (dp0 = dp) ”
  &&  “ (tp <> 0) ”
  &&  “ (dp_2 = tp) ”
  &&  “ (dn0 > 2) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (l_rem)) = dn0) ”
  &&  “ (((@Zlength Z) (l_tail)) = (nn0 - dn0 )) ”
  &&  “ (((@Zlength Z) (l_dp)) = dn0) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ (list_within_bound UINT_MOD l_rem ) ”
  &&  “ (list_within_bound UINT_MOD l_tail ) ”
  &&  “ (list_within_bound UINT_MOD l_dp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_rem)) = rv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv )) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d_orig) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_dp)) = norm_val) ”
  &&  “ (is_compact_Z UINT_MOD norm_val dn0 ) ”
  &&  (mpd_store_Z_compact UINT_MOD tp norm_val dn0 )
  **  (UIntArray.undef_seg tp dn0 dn0 )
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> d1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> d0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> di)
.

Definition mpn_div_qr_partial_solve_wit_9 :=
forall (qp0: Z) (np0: Z) (dp0: Z) (nn0: Z) (dn0: Z) (l_np: (@list Z)) (d_orig: Z) (dp: Z) (l_q: (@list Z)) (l_rem: (@list Z)) (l_tail: (@list Z)) (qv: Z) (rv: Z) (inv: Z)  (PreH1 : (dp0 = dp)) (PreH2 : (dn0 > 0)) (PreH3 : (dn0 <= nn0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 ))) (PreH6 : (((@Zlength Z) (l_rem)) = dn0)) (PreH7 : (((@Zlength Z) (l_tail)) = (nn0 - dn0 ))) (PreH8 : (list_within_bound UINT_MOD l_q )) (PreH9 : (list_within_bound UINT_MOD l_rem )) (PreH10 : (list_within_bound UINT_MOD l_tail )) (PreH11 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH12 : ((list_to_Z (UINT_MOD) (l_rem)) = rv)) (PreH13 : ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + rv ))) (PreH14 : (0 <= rv)) (PreH15 : (rv < d_orig)),
  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
  **  (div_inverse_slot inv )
|--
  “ (dp0 = dp) ”
  &&  “ (dn0 > 0) ”
  &&  “ (dn0 <= nn0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_q)) = ((nn0 - dn0 ) + 1 )) ”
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
  &&  (div_inverse_slot inv )
  **  (optional_q_full qp0 ((nn0 - dn0 ) + 1 ) l_q )
  **  (UIntArray.seg np0 0 dn0 l_rem )
  **  (UIntArray.seg np0 dn0 nn0 l_tail )
  **  (mpd_store_Z_compact UINT_MOD dp0 d_orig dn0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_div_qr_safety_wit_1 : mpn_div_qr_safety_wit_1.
Axiom proof_of_mpn_div_qr_safety_wit_2 : mpn_div_qr_safety_wit_2.
Axiom proof_of_mpn_div_qr_safety_wit_3 : mpn_div_qr_safety_wit_3.
Axiom proof_of_mpn_div_qr_safety_wit_4 : mpn_div_qr_safety_wit_4.
Axiom proof_of_mpn_div_qr_safety_wit_5 : mpn_div_qr_safety_wit_5.
Axiom proof_of_mpn_div_qr_safety_wit_6 : mpn_div_qr_safety_wit_6.
Axiom proof_of_mpn_div_qr_safety_wit_7 : mpn_div_qr_safety_wit_7.
Axiom proof_of_mpn_div_qr_safety_wit_8 : mpn_div_qr_safety_wit_8.
Axiom proof_of_mpn_div_qr_entail_wit_1 : mpn_div_qr_entail_wit_1.
Axiom proof_of_mpn_div_qr_entail_wit_2 : mpn_div_qr_entail_wit_2.
Axiom proof_of_mpn_div_qr_entail_wit_3 : mpn_div_qr_entail_wit_3.
Axiom proof_of_mpn_div_qr_entail_wit_4 : mpn_div_qr_entail_wit_4.
Axiom proof_of_mpn_div_qr_entail_wit_5 : mpn_div_qr_entail_wit_5.
Axiom proof_of_mpn_div_qr_entail_wit_6_1 : mpn_div_qr_entail_wit_6_1.
Axiom proof_of_mpn_div_qr_entail_wit_6_2 : mpn_div_qr_entail_wit_6_2.
Axiom proof_of_mpn_div_qr_entail_wit_6_3 : mpn_div_qr_entail_wit_6_3.
Axiom proof_of_mpn_div_qr_entail_wit_6_4 : mpn_div_qr_entail_wit_6_4.
Axiom proof_of_mpn_div_qr_entail_wit_7_1 : mpn_div_qr_entail_wit_7_1.
Axiom proof_of_mpn_div_qr_entail_wit_7_2 : mpn_div_qr_entail_wit_7_2.
Axiom proof_of_mpn_div_qr_entail_wit_7_3 : mpn_div_qr_entail_wit_7_3.
Axiom proof_of_mpn_div_qr_entail_wit_8_1 : mpn_div_qr_entail_wit_8_1.
Axiom proof_of_mpn_div_qr_entail_wit_8_2 : mpn_div_qr_entail_wit_8_2.
Axiom proof_of_mpn_div_qr_entail_wit_8_3 : mpn_div_qr_entail_wit_8_3.
Axiom proof_of_mpn_div_qr_entail_wit_9_1 : mpn_div_qr_entail_wit_9_1.
Axiom proof_of_mpn_div_qr_entail_wit_9_2 : mpn_div_qr_entail_wit_9_2.
Axiom proof_of_mpn_div_qr_entail_wit_9_3 : mpn_div_qr_entail_wit_9_3.
Axiom proof_of_mpn_div_qr_entail_wit_10 : mpn_div_qr_entail_wit_10.
Axiom proof_of_mpn_div_qr_entail_wit_11_1 : mpn_div_qr_entail_wit_11_1.
Axiom proof_of_mpn_div_qr_entail_wit_11_2 : mpn_div_qr_entail_wit_11_2.
Axiom proof_of_mpn_div_qr_entail_wit_11_3 : mpn_div_qr_entail_wit_11_3.
Axiom proof_of_mpn_div_qr_entail_wit_12 : mpn_div_qr_entail_wit_12.
Axiom proof_of_mpn_div_qr_return_wit_1 : mpn_div_qr_return_wit_1.
Axiom proof_of_mpn_div_qr_partial_solve_wit_1 : mpn_div_qr_partial_solve_wit_1.
Axiom proof_of_mpn_div_qr_partial_solve_wit_2 : mpn_div_qr_partial_solve_wit_2.
Axiom proof_of_mpn_div_qr_partial_solve_wit_3 : mpn_div_qr_partial_solve_wit_3.
Axiom proof_of_mpn_div_qr_partial_solve_wit_4_pure : mpn_div_qr_partial_solve_wit_4_pure.
Axiom proof_of_mpn_div_qr_partial_solve_wit_4 : mpn_div_qr_partial_solve_wit_4.
Axiom proof_of_mpn_div_qr_partial_solve_wit_5 : mpn_div_qr_partial_solve_wit_5.
Axiom proof_of_mpn_div_qr_partial_solve_wit_6 : mpn_div_qr_partial_solve_wit_6.
Axiom proof_of_mpn_div_qr_partial_solve_wit_7 : mpn_div_qr_partial_solve_wit_7.
Axiom proof_of_mpn_div_qr_partial_solve_wit_8 : mpn_div_qr_partial_solve_wit_8.
Axiom proof_of_mpn_div_qr_partial_solve_wit_9 : mpn_div_qr_partial_solve_wit_9.

End VC_Correct.
