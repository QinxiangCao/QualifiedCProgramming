From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_rshift.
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
End mpn_rshift.
End Specs.

Module FnPtrSpec.
Module mpn_rshift.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_rshift" ) ) Specs.mpn_rshift.shifted.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_rshift" ) ) Specs.mpn_rshift.inplace.
End mpn_rshift.
End FnPtrSpec.

(*----- Function mpn_rshift -----*)

Definition mpn_rshift_safety_wit_1 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (up = (rp + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH8 : (list_within_bound UINT_MOD l_up )),
  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |->_)
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.full rp (n + off ) l_up )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_rshift_safety_wit_2 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_rshift_safety_wit_3 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_rshift_safety_wit_4 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> (up + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0))
|--
  “ ((32 - cnt ) <= 31) ”
  &&  “ (0 <= (32 - cnt )) ”
.

Definition mpn_rshift_safety_wit_5 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> (up + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
  **  ((( &( "retval" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0))
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_rshift_safety_wit_6 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> (up + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
  **  ((( &( "retval" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt))
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0))
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_rshift_safety_wit_7 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> (up + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
  **  ((( &( "retval" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt))
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_rshift_safety_wit_8 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = ((n - i ) - 1 ))) (PreH4 : (off >= 0)) (PreH5 : (n > 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (tnc = (32 - cnt ))) (PreH10 : (up = (rp + (off * sizeof(UINT))))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH14 : (((@Zlength Z) (l_done)) = i)) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH18 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH19 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH20 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> up_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_rshift_safety_wit_9 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> up_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_rshift_safety_wit_10 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> up_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_rshift_safety_wit_11 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> (up_2 + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_rshift_safety_wit_12 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> (up_2 + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (tnc <= 31) ”
  &&  “ (0 <= tnc) ”
.

Definition mpn_rshift_safety_wit_13 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) ((Z.lor low_limb (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) tnc)) (32)))) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> (up_2 + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_rshift_safety_wit_14 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) ((Z.lor low_limb (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) tnc)) (32)))) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> (rp_2 + (1 * sizeof(UINT))))
  **  ((( &( "up" ) )) # Ptr  |-> (up_2 + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_rshift_safety_wit_15 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) ((Z.lor low_limb (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) tnc)) (32)))) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> (rp_2 + (1 * sizeof(UINT))))
  **  ((( &( "up" ) )) # Ptr  |-> (up_2 + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) cnt))
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_rshift_safety_wit_16 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) ((Z.lor low_limb (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) tnc)) (32)))) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  ((( &( "rp" ) )) # Ptr  |-> (rp_2 + (1 * sizeof(UINT))))
  **  ((( &( "up" ) )) # Ptr  |-> (up_2 + (1 * sizeof(UINT))))
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) cnt))
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_rshift_safety_wit_17 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = 0)) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp_2)
  **  ((( &( "up" ) )) # Ptr  |-> up_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l_up)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_rshift_entail_wit_1 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  EX (i: Z)  (l_done: (@list Z)) ,
  “ ((up + (1 * sizeof(UINT))) = (up + ((i + 1 ) * sizeof(UINT)))) ”
  &&  “ ((n - 1 ) = ((n - i ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ ((32 - cnt ) = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (i = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) = ((@Znth Z) ((off + i )) (l_up) (0))) ”
  &&  “ ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt) = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)) = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt) * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + ((unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)) ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + 0 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) ((@nil Z))) + ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt) * (Z.pow (UINT_MOD) (0)) ) ) * (Z.pow (2) (cnt)) ) + ((unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)) ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)) = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt) = (((@Znth Z) ((off + 0 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) = ((@Znth Z) ((off + 0 )) (l_up) (0))) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (UIntArray.seg rp 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l_up)) )
).

Definition mpn_rshift_entail_wit_1_split_goal_1 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + 0 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) ((@nil Z))) + ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt) * (Z.pow (UINT_MOD) (0)) ) ) * (Z.pow (2) (cnt)) ) + ((unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)) ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
.

Definition mpn_rshift_entail_wit_1_split_goal_2 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ ((unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) (32 - cnt ))) (32)) = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
.

Definition mpn_rshift_entail_wit_1_split_goal_3 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) cnt) = (((@Znth Z) ((off + 0 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
.

Definition mpn_rshift_entail_wit_1_split_goal_4 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ ((Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0) = ((@Znth Z) ((off + 0 )) (l_up) (0))) ”
.

Definition mpn_rshift_entail_wit_1_split_goal_5 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ (list_within_bound UINT_MOD (@nil Z) ) ”
.

Definition mpn_rshift_entail_wit_1_split_goal_6 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition mpn_rshift_entail_wit_1_split_goal_spatial :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  (UIntArray.seg rp 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l_up)) )
.

Definition mpn_rshift_entail_wit_2 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH2 : (n_2 = ((n - i ) - 1 ))) (PreH3 : (off >= 0)) (PreH4 : (n > 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (tnc = (32 - cnt ))) (PreH9 : (up = (rp + (off * sizeof(UINT))))) (PreH10 : (i = 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH14 : (l_done = (@nil Z))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (i_2: Z)  (l_done_2: (@list Z)) ,
  “ (rp = (rp + (i_2 * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i_2 + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - i_2 ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done_2)) = i_2) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i_2 )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i_2 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i_2 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (i_2)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 i_2 l_done_2 )
  **  (UIntArray.seg rp i_2 (n + off ) ((@sublist Z) (i_2) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH2 : (n_2 = ((n - i ) - 1 ))) (PreH3 : (off >= 0)) (PreH4 : (n > 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (tnc = (32 - cnt ))) (PreH9 : (up = (rp + (off * sizeof(UINT))))) (PreH10 : (i = 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH14 : (l_done = (@nil Z))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (l_done_2: (@list Z)) ,
  “ (rp = (rp + (((@Zlength Z) (l_done_2)) * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((((@Zlength Z) (l_done_2)) + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - ((@Zlength Z) (l_done_2)) ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= ((@Zlength Z) (l_done_2))) ”
  &&  “ (((@Zlength Z) (l_done_2)) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (((@Zlength Z) (l_done_2)))) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 ((@Zlength Z) (l_done_2)) l_done_2 )
  **  (UIntArray.seg rp ((@Zlength Z) (l_done_2)) (n + off ) ((@sublist Z) (((@Zlength Z) (l_done_2))) ((n + off )) (l_up)) )
).

Definition mpn_rshift_entail_wit_3 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (n_2 <> 0)) (PreH2 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH3 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (i_2: Z)  (l_done_2: (@list Z)) ,
  “ (rp_2 = (rp + (i_2 * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i_2 + 1 ) * sizeof(UINT)))) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - i_2 ) - 1 )) ”
  &&  “ (n_2 <> 0) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (0 <= i_2) ”
  &&  “ ((i_2 + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done_2)) = i_2) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i_2 )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i_2 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i_2 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (i_2)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 i_2 l_done_2 )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i_2) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) ((off + i_2 ) + 1 ) ((@sublist Z) ((i_2 + 1 )) (((off + i_2 ) + 1 )) (l_up)) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i_2 ) + 1 )) (((off + i_2 ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i_2 ) + 2 ) (n + off ) ((@sublist Z) (((off + i_2 ) + 2 )) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (n_2 <> 0)) (PreH2 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH3 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (l_done_2: (@list Z)) ,
  “ (rp_2 = (rp + (((@Zlength Z) (l_done_2)) * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((((@Zlength Z) (l_done_2)) + 1 ) * sizeof(UINT)))) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - ((@Zlength Z) (l_done_2)) ) - 1 )) ”
  &&  “ (n_2 <> 0) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (0 <= ((@Zlength Z) (l_done_2))) ”
  &&  “ ((((@Zlength Z) (l_done_2)) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (((@Zlength Z) (l_done_2)))) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 ((@Zlength Z) (l_done_2)) l_done_2 )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (((@Zlength Z) (l_done_2))) ((((@Zlength Z) (l_done_2)) + 1 )) (l_up)) )
  **  (UIntArray.seg rp (((@Zlength Z) (l_done_2)) + 1 ) ((off + ((@Zlength Z) (l_done_2)) ) + 1 ) ((@sublist Z) ((((@Zlength Z) (l_done_2)) + 1 )) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (l_up)) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (((off + ((@Zlength Z) (l_done_2)) ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((off + ((@Zlength Z) (l_done_2)) ) + 2 ) (n + off ) ((@sublist Z) (((off + ((@Zlength Z) (l_done_2)) ) + 2 )) ((n + off )) (l_up)) )
).

Definition mpn_rshift_entail_wit_4 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) ((Z.lor low_limb (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) tnc)) (32)))) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  EX (i_2: Z)  (l_done_2: (@list Z)) ,
  “ ((rp_2 + (1 * sizeof(UINT))) = (rp + (i_2 * sizeof(UINT)))) ”
  &&  “ ((up_2 + (1 * sizeof(UINT))) = (up + ((i_2 + 1 ) * sizeof(UINT)))) ”
  &&  “ ((n_2 - 1 ) = ((n - i_2 ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done_2)) = i_2) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) = ((@Znth Z) ((off + i_2 )) (l_up) (0))) ”
  &&  “ ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) cnt) = (((@Znth Z) ((off + i_2 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i_2 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) cnt) * (Z.pow (UINT_MOD) (i_2)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 i_2 l_done_2 )
  **  (UIntArray.seg rp i_2 (n + off ) ((@sublist Z) (i_2) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) ((Z.lor low_limb (unsigned_last_nbits ((Z.shiftl (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) tnc)) (32)))) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  EX (l_done_2: (@list Z)) ,
  “ ((rp_2 + (1 * sizeof(UINT))) = (rp + (((@Zlength Z) (l_done_2)) * sizeof(UINT)))) ”
  &&  “ ((up_2 + (1 * sizeof(UINT))) = (up + ((((@Zlength Z) (l_done_2)) + 1 ) * sizeof(UINT)))) ”
  &&  “ ((n_2 - 1 ) = ((n - ((@Zlength Z) (l_done_2)) ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= ((@Zlength Z) (l_done_2))) ”
  &&  “ (((@Zlength Z) (l_done_2)) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) = ((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0))) ”
  &&  “ ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) cnt) = (((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + ((Z.shiftr (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0) cnt) * (Z.pow (UINT_MOD) (((@Zlength Z) (l_done_2)))) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 ((@Zlength Z) (l_done_2)) l_done_2 )
  **  (UIntArray.seg rp ((@Zlength Z) (l_done_2)) (n + off ) ((@sublist Z) (((@Zlength Z) (l_done_2))) ((n + off )) (l_up)) )
).

Definition mpn_rshift_entail_wit_5 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = ((n - i ) - 1 ))) (PreH4 : (off >= 0)) (PreH5 : (n > 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (tnc = (32 - cnt ))) (PreH10 : (up = (rp + (off * sizeof(UINT))))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH14 : (((@Zlength Z) (l_done)) = i)) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH18 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH19 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH20 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (i_2: Z)  (l_done_2: (@list Z)) ,
  “ (rp_2 = (rp + (i_2 * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i_2 + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - i_2 ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done_2)) = i_2) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i_2 )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i_2 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i_2 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (i_2)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 i_2 l_done_2 )
  **  (UIntArray.seg rp i_2 (n + off ) ((@sublist Z) (i_2) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = ((n - i ) - 1 ))) (PreH4 : (off >= 0)) (PreH5 : (n > 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (tnc = (32 - cnt ))) (PreH10 : (up = (rp + (off * sizeof(UINT))))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH14 : (((@Zlength Z) (l_done)) = i)) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH18 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH19 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH20 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (l_done_2: (@list Z)) ,
  “ (rp_2 = (rp + (((@Zlength Z) (l_done_2)) * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((((@Zlength Z) (l_done_2)) + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - ((@Zlength Z) (l_done_2)) ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= ((@Zlength Z) (l_done_2))) ”
  &&  “ (((@Zlength Z) (l_done_2)) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (((@Zlength Z) (l_done_2)))) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 ((@Zlength Z) (l_done_2)) l_done_2 )
  **  (UIntArray.seg rp ((@Zlength Z) (l_done_2)) (n + off ) ((@sublist Z) (((@Zlength Z) (l_done_2))) ((n + off )) (l_up)) )
).

Definition mpn_rshift_entail_wit_6 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (n_2 = 0)) (PreH2 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH3 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (i_2: Z)  (l_done_2: (@list Z)) ,
  “ (rp_2 = (rp + (i_2 * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i_2 + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = 0) ”
  &&  “ (n_2 = ((n - i_2 ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done_2)) = i_2) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i_2 )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i_2 )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i_2 ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (i_2)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 i_2 l_done_2 )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i_2) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) (n + off ) ((@sublist Z) ((i_2 + 1 )) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (n_2 = 0)) (PreH2 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH3 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i (n + off ) ((@sublist Z) (i) ((n + off )) (l_up)) )
|--
  EX (l_done_2: (@list Z)) ,
  “ (rp_2 = (rp + (((@Zlength Z) (l_done_2)) * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((((@Zlength Z) (l_done_2)) + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = 0) ”
  &&  “ (n_2 = ((n - ((@Zlength Z) (l_done_2)) ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= ((@Zlength Z) (l_done_2))) ”
  &&  “ (((@Zlength Z) (l_done_2)) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + ((@Zlength Z) (l_done_2)) )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + ((@Zlength Z) (l_done_2)) ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done_2)) + (low_limb * (Z.pow (UINT_MOD) (((@Zlength Z) (l_done_2)))) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 ((@Zlength Z) (l_done_2)) l_done_2 )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (((@Zlength Z) (l_done_2))) ((((@Zlength Z) (l_done_2)) + 1 )) (l_up)) )
  **  (UIntArray.seg rp (((@Zlength Z) (l_done_2)) + 1 ) (n + off ) ((@sublist Z) ((((@Zlength Z) (l_done_2)) + 1 )) ((n + off )) (l_up)) )
).

Definition mpn_rshift_entail_wit_7 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = 0)) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) (low_limb) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l_up)) )
|--
  EX (l_out: (@list Z)) ,
  “ (rp_2 = (rp + ((n - 1 ) * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + (n * sizeof(UINT)))) ”
  &&  “ (n_2 = 0) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 n l_out )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = 0)) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.full rp_2 1 ((@replace_Znth Z) (0) (low_limb) (((@sublist Z) (i) ((i + 1 )) (l_up)))) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l_up)) )
|--
  EX (l_out: (@list Z)) ,
  “ (rp_2 = (rp + ((n - 1 ) * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + (n * sizeof(UINT)))) ”
  &&  “ (n_2 = 0) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (UIntArray.seg rp 0 n l_out )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )
).

Definition mpn_rshift_return_wit_1 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_out: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + ((n - 1 ) * sizeof(UINT))))) (PreH2 : (up_2 = (up + (n * sizeof(UINT))))) (PreH3 : (n_2 = 0)) (PreH4 : (off >= 0)) (PreH5 : (n > 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (tnc = (32 - cnt ))) (PreH10 : (up = (rp + (off * sizeof(UINT))))) (PreH11 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH12 : (((@Zlength Z) (l_out)) = n)) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_out )) (PreH15 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH16 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 n l_out )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )
|--
  EX (l_out_2: (@list Z)) ,
  “ (((@Zlength Z) (l_out_2)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out_2 ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out_2)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.seg rp 0 n l_out_2 )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )
.

Definition mpn_rshift_partial_solve_wit_1 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (up = (rp + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp (n + off ) l_up )
|--
  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full rp (n + off ) l_up )
.

Definition mpn_rshift_partial_solve_wit_2 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (up = (rp + (off * sizeof(UINT))))) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (off >= 0)) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (up = (rp + (off * sizeof(UINT))))) (PreH8 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
|--
  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (((up + (0 * sizeof(UINT)))) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (off) ((off + 1 )) (l_up)) 0))
  **  (UIntArray.missing_i up 0 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
.

Definition mpn_rshift_partial_solve_wit_3 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (rp_2 = (rp + (i * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i + 1 ) * sizeof(UINT)))) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - i ) - 1 )) ”
  &&  “ (n_2 <> 0) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (((up_2 + (0 * sizeof(UINT)))) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) 0))
  **  (UIntArray.missing_i up_2 0 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
.

Definition mpn_rshift_partial_solve_wit_4 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (up = (rp + (off * sizeof(UINT))))) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (n_2 <> 0)) (PreH6 : (off >= 0)) (PreH7 : (n > 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (1 <= cnt)) (PreH10 : (cnt < 32)) (PreH11 : (tnc = (32 - cnt ))) (PreH12 : (0 <= i)) (PreH13 : ((i + 1 ) < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
|--
  “ (rp_2 = (rp + (i * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i + 1 ) * sizeof(UINT)))) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (n_2 = ((n - i ) - 1 )) ”
  &&  “ (n_2 <> 0) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (((rp_2 + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp_2 0 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up_2 0 1 ((@sublist Z) (((off + i ) + 1 )) (((off + i ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) ((off + i ) + 1 ) ((@sublist Z) ((i + 1 )) (((off + i ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((off + i ) + 2 ) (n + off ) ((@sublist Z) (((off + i ) + 2 )) ((n + off )) (l_up)) )
.

Definition mpn_rshift_partial_solve_wit_5 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (i: Z) (l_done: (@list Z)) (rp_2: Z) (up_2: Z) (n_2: Z) (tnc: Z) (high_limb: Z) (low_limb: Z) (retval: Z)  (PreH1 : (rp_2 = (rp + (i * sizeof(UINT))))) (PreH2 : (up_2 = (up + ((i + 1 ) * sizeof(UINT))))) (PreH3 : (n_2 = 0)) (PreH4 : (n_2 = ((n - i ) - 1 ))) (PreH5 : (off >= 0)) (PreH6 : (n > 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (tnc = (32 - cnt ))) (PreH11 : (up = (rp + (off * sizeof(UINT))))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (l_up)) = (n + off ))) (PreH15 : (((@Zlength Z) (l_done)) = i)) (PreH16 : (list_within_bound UINT_MOD l_up )) (PreH17 : (list_within_bound UINT_MOD l_done )) (PreH18 : (high_limb = ((@Znth Z) ((off + i )) (l_up) (0)))) (PreH19 : (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) ))) (PreH20 : (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32)))) (PreH21 : ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp_2 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l_up)) )
|--
  “ (rp_2 = (rp + (i * sizeof(UINT)))) ”
  &&  “ (up_2 = (up + ((i + 1 ) * sizeof(UINT)))) ”
  &&  “ (n_2 = 0) ”
  &&  “ (n_2 = ((n - i ) - 1 )) ”
  &&  “ (off >= 0) ”
  &&  “ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (high_limb = ((@Znth Z) ((off + i )) (l_up) (0))) ”
  &&  “ (low_limb = (((@Znth Z) ((off + i )) (l_up) (0)) ÷ (Z.pow (2) (cnt)) )) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) (tnc)) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) (((off + i ) + 1 )) (l_up)))) = ((((list_to_Z (UINT_MOD) (l_done)) + (low_limb * (Z.pow (UINT_MOD) (i)) ) ) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) (tnc)) ) )) ”
  &&  (((rp_2 + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp_2 0 0 1 ((@sublist Z) (i) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l_up)) )
.

Definition mpn_rshift_which_implies_wit_1 :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z)  (PreH1 : (off >= 0)) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (up = (rp + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l_up)) = (n + off ))),
  (UIntArray.full rp (n + off ) l_up )
|--
  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z)  (PreH1 : (off >= 0)) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (up = (rp + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l_up)) = (n + off ))),
  (UIntArray.full rp (n + off ) l_up )
|--
  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
).

Definition mpn_rshift_which_implies_wit_1_split_goal_spatial :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z)  (PreH1 : (off >= 0)) (PreH2 : (n > 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (up = (rp + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l_up)) = (n + off ))),
  (UIntArray.full rp (n + off ) l_up )
|--
  (UIntArray.seg rp 0 off ((@sublist Z) (0) (off) (l_up)) )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (off) ((off + 1 )) (l_up)) )
  **  (UIntArray.seg rp (off + 1 ) (n + off ) ((@sublist Z) ((off + 1 )) ((n + off )) (l_up)) )
.

(* Shallow FunAssertion specs for mpn_rshift. *)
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

Definition mpn_rshift_shifted_entail_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) ,
  (“ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up ))
|--
EX (l_up_2: (@list Z)) (off: Z) ,
  (“ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up_2)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up_2 ) ”
  &&  (UIntArray.full rp (n + off ) l_up_2 ))
  **
  (ALL (retval: Z),
  (EX (l_out_2: (@list Z)) ,
  “ (((@Zlength Z) (l_out_2)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out_2 ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up_2) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up_2)))) = (((list_to_Z (UINT_MOD) (l_out_2)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.seg rp 0 n l_out_2 )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up_2)) ))
  -*
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (0) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_up)) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.full rp n l_out )))
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_rshift_safety_wit_1 : mpn_rshift_safety_wit_1.
Axiom proof_of_mpn_rshift_safety_wit_2 : mpn_rshift_safety_wit_2.
Axiom proof_of_mpn_rshift_safety_wit_3 : mpn_rshift_safety_wit_3.
Axiom proof_of_mpn_rshift_safety_wit_4 : mpn_rshift_safety_wit_4.
Axiom proof_of_mpn_rshift_safety_wit_5 : mpn_rshift_safety_wit_5.
Axiom proof_of_mpn_rshift_safety_wit_6 : mpn_rshift_safety_wit_6.
Axiom proof_of_mpn_rshift_safety_wit_7 : mpn_rshift_safety_wit_7.
Axiom proof_of_mpn_rshift_safety_wit_8 : mpn_rshift_safety_wit_8.
Axiom proof_of_mpn_rshift_safety_wit_9 : mpn_rshift_safety_wit_9.
Axiom proof_of_mpn_rshift_safety_wit_10 : mpn_rshift_safety_wit_10.
Axiom proof_of_mpn_rshift_safety_wit_11 : mpn_rshift_safety_wit_11.
Axiom proof_of_mpn_rshift_safety_wit_12 : mpn_rshift_safety_wit_12.
Axiom proof_of_mpn_rshift_safety_wit_13 : mpn_rshift_safety_wit_13.
Axiom proof_of_mpn_rshift_safety_wit_14 : mpn_rshift_safety_wit_14.
Axiom proof_of_mpn_rshift_safety_wit_15 : mpn_rshift_safety_wit_15.
Axiom proof_of_mpn_rshift_safety_wit_16 : mpn_rshift_safety_wit_16.
Axiom proof_of_mpn_rshift_safety_wit_17 : mpn_rshift_safety_wit_17.
Axiom proof_of_mpn_rshift_entail_wit_1 : mpn_rshift_entail_wit_1.
Axiom proof_of_mpn_rshift_entail_wit_2 : mpn_rshift_entail_wit_2.
Axiom proof_of_mpn_rshift_entail_wit_3 : mpn_rshift_entail_wit_3.
Axiom proof_of_mpn_rshift_entail_wit_4 : mpn_rshift_entail_wit_4.
Axiom proof_of_mpn_rshift_entail_wit_5 : mpn_rshift_entail_wit_5.
Axiom proof_of_mpn_rshift_entail_wit_6 : mpn_rshift_entail_wit_6.
Axiom proof_of_mpn_rshift_entail_wit_7 : mpn_rshift_entail_wit_7.
Axiom proof_of_mpn_rshift_return_wit_1 : mpn_rshift_return_wit_1.
Axiom proof_of_mpn_rshift_partial_solve_wit_1 : mpn_rshift_partial_solve_wit_1.
Axiom proof_of_mpn_rshift_partial_solve_wit_2 : mpn_rshift_partial_solve_wit_2.
Axiom proof_of_mpn_rshift_partial_solve_wit_3 : mpn_rshift_partial_solve_wit_3.
Axiom proof_of_mpn_rshift_partial_solve_wit_4 : mpn_rshift_partial_solve_wit_4.
Axiom proof_of_mpn_rshift_partial_solve_wit_5 : mpn_rshift_partial_solve_wit_5.
Axiom proof_of_mpn_rshift_which_implies_wit_1 : mpn_rshift_which_implies_wit_1.
Axiom proof_of_mpn_rshift_shifted_entail_inplace : mpn_rshift_shifted_entail_inplace.

End VC_Correct.
