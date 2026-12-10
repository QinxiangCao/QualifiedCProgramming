From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_lshift.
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
End mpn_lshift.
End Specs.

Module FnPtrSpec.
Module mpn_lshift.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.shifted.
Definition inplace : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.inplace.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.nonalias.
End mpn_lshift.
End FnPtrSpec.

(*----- Function mpn_lshift -----*)

Definition mpn_lshift_safety_wit_1_shifted :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ ((False \/ (True /\ (off = 0))) \/ (True /\ (off > 0))) ”
.

Definition mpn_lshift_safety_wit_2_off_zero :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |->_)
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_lshift_safety_wit_3_off_pos :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |->_)
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_lshift_safety_wit_4_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |->_)
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_lshift_safety_wit_5_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |->_)
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.full up n l_up )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_lshift_safety_wit_6_off_zero :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_lshift_safety_wit_7_off_zero :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_8_off_pos :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_lshift_safety_wit_9_off_pos :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_10_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_lshift_safety_wit_11_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_12_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.full up n l_up )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_lshift_safety_wit_13_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |->_)
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_14_off_zero :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ ((32 - cnt ) <= 31) ”
  &&  “ (0 <= (32 - cnt )) ”
.

Definition mpn_lshift_safety_wit_15_off_pos :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ ((32 - cnt ) <= 31) ”
  &&  “ (0 <= (32 - cnt )) ”
.

Definition mpn_lshift_safety_wit_16_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth (n - 1 ) l_up 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.undef_full rp n )
|--
  “ ((32 - cnt ) <= 31) ”
  &&  “ (0 <= (32 - cnt )) ”
.

Definition mpn_lshift_safety_wit_17_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |->_)
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth (n - 1 ) l_up 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ ((32 - cnt ) <= 31) ”
  &&  “ (0 <= (32 - cnt )) ”
.

Definition mpn_lshift_safety_wit_18_off_zero :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |-> (Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_19_off_pos :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |-> (Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  (UIntArray.undef_seg up n (n + off ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_20_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |-> (Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth (n - 1 ) l_up 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  (UIntArray.undef_full rp n )
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_21_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
  **  ((( &( "i" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "retval" ) )) # UInt  |-> (Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )))
  **  ((( &( "tnc" ) )) # UInt  |-> (32 - cnt ))
  **  ((( &( "low_limb" ) )) # UInt  |-> (Znth (n - 1 ) l_up 0))
  **  ((( &( "high_limb" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_22_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (tnc_2 = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb_2)) (PreH5 : (low_limb_2 <= UINT_MAX)) (PreH6 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH14 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)) (PreH17 : (tnc = (32 - cnt ))) (PreH18 : (1 <= cnt)) (PreH19 : (cnt < 32)) (PreH20 : (0 <= low_limb)) (PreH21 : (low_limb <= UINT_MAX)) (PreH22 : (i = (n - 1 ))) (PreH23 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (((@Zlength Z) (l_up)) = n)) (PreH27 : (l_done = (@nil Z))) (PreH28 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH29 : (list_within_bound UINT_MOD l_up )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH34 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_23_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (tnc_2 = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb_2)) (PreH5 : (low_limb_2 <= UINT_MAX)) (PreH6 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH14 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)) (PreH17 : (tnc = (32 - cnt ))) (PreH18 : (1 <= cnt)) (PreH19 : (cnt < 32)) (PreH20 : (0 <= low_limb)) (PreH21 : (low_limb <= UINT_MAX)) (PreH22 : (i = (n - 1 ))) (PreH23 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (((@Zlength Z) (l_up)) = n)) (PreH27 : (l_done = (@nil Z))) (PreH28 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH29 : (list_within_bound UINT_MOD l_up )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH34 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
  **  (UIntArray.full up n l_up )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_24_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc_2 = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 < n)) (PreH8 : (((@Zlength Z) (l_up)) = n)) (PreH9 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH10 : (list_within_bound UINT_MOD l_up )) (PreH11 : (list_within_bound UINT_MOD l_done_2 )) (PreH12 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH13 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH14 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (off = 0)) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (i = (n - 1 ))) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (((@Zlength Z) (l_up)) = n)) (PreH25 : (l_done = (@nil Z))) (PreH26 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH27 : (list_within_bound UINT_MOD l_up )) (PreH28 : (list_within_bound UINT_MOD l_done )) (PreH29 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH30 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH31 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH32 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_25_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (off > 0)) (PreH2 : (rp = (up + (off * sizeof(UINT))))) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off > 0)) (PreH18 : (rp = (up + (off * sizeof(UINT))))) (PreH19 : ((n + off ) <= INT_MAX)) (PreH20 : (tnc = (32 - cnt ))) (PreH21 : (1 <= cnt)) (PreH22 : (cnt < 32)) (PreH23 : (i = (n - 1 ))) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (((@Zlength Z) (l_up)) = n)) (PreH27 : (l_done = (@nil Z))) (PreH28 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH29 : (list_within_bound UINT_MOD l_up )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_26_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  “ ((i_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 - 1 )) ”
.

Definition mpn_lshift_safety_wit_27_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_28_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
  **  (UIntArray.full up n l_up )
|--
  “ ((i_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 - 1 )) ”
.

Definition mpn_lshift_safety_wit_29_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_30_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ ((i_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 - 1 )) ”
.

Definition mpn_lshift_safety_wit_31_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_32_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ ((i_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 - 1 )) ”
.

Definition mpn_lshift_safety_wit_33_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb_2)
  **  ((( &( "retval" ) )) # UInt  |-> retval_2)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb_2)
  **  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_34_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_lshift_safety_wit_35_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (tnc = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb)) (PreH6 : (low_limb <= UINT_MAX)) (PreH7 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done )) (PreH14 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH15 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_lshift_safety_wit_36_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH11 : (0 <= i)) (PreH12 : ((i + 1 ) < n)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH19 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_lshift_safety_wit_37_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= low_limb)) (PreH8 : (low_limb <= UINT_MAX)) (PreH9 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH10 : (0 <= i)) (PreH11 : ((i + 1 ) < n)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_lshift_safety_wit_38_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= low_limb)) (PreH8 : (low_limb <= UINT_MAX)) (PreH9 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH10 : (0 <= i)) (PreH11 : ((i + 1 ) < n)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_39_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH11 : (0 <= i)) (PreH12 : ((i + 1 ) < n)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH19 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_40_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (tnc = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb)) (PreH6 : (low_limb <= UINT_MAX)) (PreH7 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done )) (PreH14 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH15 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_41_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_lshift_safety_wit_42_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= low_limb)) (PreH8 : (low_limb <= UINT_MAX)) (PreH9 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH10 : (0 <= i)) (PreH11 : ((i + 1 ) < n)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (tnc <= 31) ”
  &&  “ (0 <= tnc) ”
.

Definition mpn_lshift_safety_wit_43_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH11 : (0 <= i)) (PreH12 : ((i + 1 ) < n)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH19 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (tnc <= 31) ”
  &&  “ (0 <= tnc) ”
.

Definition mpn_lshift_safety_wit_44_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (tnc = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb)) (PreH6 : (low_limb <= UINT_MAX)) (PreH7 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done )) (PreH14 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH15 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  “ (tnc <= 31) ”
  &&  “ (0 <= tnc) ”
.

Definition mpn_lshift_safety_wit_45_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (tnc <= 31) ”
  &&  “ (0 <= tnc) ”
.

Definition mpn_lshift_safety_wit_46_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH9 : (0 <= i)) (PreH10 : ((i + 1 ) < n)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb tnc))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_47_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH11 : (0 <= i)) (PreH12 : ((i + 1 ) < n)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH19 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |-> (Z.lor high_limb (Z.shiftr low_limb tnc)))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_48_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb tnc))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_49_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |-> (Z.lor high_limb (Z.shiftr low_limb tnc)))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (cnt <= 31) ”
  &&  “ (0 <= cnt) ”
.

Definition mpn_lshift_safety_wit_50_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (0 = 0)) (PreH3 : (off = 0)) (PreH4 : (rp = up)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (i = 0)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp 1 n l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_51_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (0 = 0)) (PreH3 : (off > 0)) (PreH4 : (rp = (up + (off * sizeof(UINT))))) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (tnc = (32 - cnt ))) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (0 <= low_limb)) (PreH10 : (low_limb <= UINT_MAX)) (PreH11 : (i = 0)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.undef_seg rp 0 1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_52_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (0 = 0)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (i = 0)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH15 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg up 1 n l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_safety_wit_53_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (0 = 0)) (PreH2 : (tnc = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb)) (PreH6 : (low_limb <= UINT_MAX)) (PreH7 : (i = 0)) (PreH8 : (((@Zlength Z) (l_up)) = n)) (PreH9 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH10 : (list_within_bound UINT_MOD l_up )) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH13 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH14 : (rp <> up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.undef_seg rp 0 1 )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "tnc" ) )) # UInt  |-> tnc)
  **  ((( &( "low_limb" ) )) # UInt  |-> low_limb)
  **  ((( &( "retval" ) )) # UInt  |-> retval)
  **  ((( &( "high_limb" ) )) # UInt  |-> high_limb)
  **  (UIntArray.seg rp 1 n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_lshift_entail_wit_1_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
|--
  “ (rp <> up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_entail_wit_2_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
|--
  “ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up )
.

Definition mpn_lshift_entail_wit_3_nonalias :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.undef_seg rp 0 n )
  **  (UIntArray.seg rp n n (@nil Z) )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done: (@list Z)) ,
  “ ((32 - cnt ) = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth (n - 1 ) l_up 0)) ”
  &&  “ ((Znth (n - 1 ) l_up 0) <= UINT_MAX) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ ((Znth (n - 1 ) l_up 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.undef_seg rp 0 ((n - 1 ) + 1 ) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n l_done )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ ((Znth (n - 1 ) l_up 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (n - 1 ) l_up 0)) ”
  &&  (UIntArray.seg rp ((n - 1 ) + 1 ) n (@nil Z) )
).

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_1 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_2 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ ((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_3 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_4 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ (list_within_bound UINT_MOD (@nil Z) ) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_5 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_6 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ ((Znth (n - 1 ) l_up 0) <= UINT_MAX) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_7 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  “ (0 <= (Znth (n - 1 ) l_up 0)) ”
.

Definition mpn_lshift_entail_wit_3_nonalias_split_goal_spatial :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp <> up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg rp n n (@nil Z) )
|--
  (UIntArray.seg rp ((n - 1 ) + 1 ) n (@nil Z) )
.

Definition mpn_lshift_entail_wit_4_inplace :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.seg up n n (@nil Z) )
|--
  EX (l_done: (@list Z)) ,
  “ ((32 - cnt ) = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth (n - 1 ) l_up 0)) ”
  &&  “ ((Znth (n - 1 ) l_up 0) <= UINT_MAX) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ ((Znth (n - 1 ) l_up 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.seg up ((n - 1 ) + 1 ) n l_done )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ ((Znth (n - 1 ) l_up 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (n - 1 ) l_up 0)) ”
  &&  “ (((@sublist Z) (0) (n) (l_up)) = ((@app Z) (((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up))) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)))) = (((n - 1 ) + 1 ) - 0 )) ”
  &&  emp
).

Definition mpn_lshift_entail_wit_4_inplace_split_goal_1 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_2 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ ((unsigned_last_nbits ((Z.shiftl (Znth (n - 1 ) l_up 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_3 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ ((Z.shiftr (Znth (n - 1 ) l_up 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_4 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ (list_within_bound UINT_MOD (@nil Z) ) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_5 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_6 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ ((Znth (n - 1 ) l_up 0) <= UINT_MAX) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_7 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ (0 <= (Znth (n - 1 ) l_up 0)) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_8 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ (((@sublist Z) (0) (n) (l_up)) = ((@app Z) (((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up))) ((@nil Z)))) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_9 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)))) = (((n - 1 ) + 1 ) - 0 )) ”
.

Definition mpn_lshift_entail_wit_4_inplace_split_goal_spatial :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)) (PreH4 : (rp = up)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.seg up n n (@nil Z) )
|--
  TT && emp 
.

Definition mpn_lshift_entail_wit_5_off_zero :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  EX (l_done: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ ((32 - cnt ) = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n l_done )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ ((Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n (@nil Z) )
).

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_1 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_2 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_3 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_4 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_5 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ (list_within_bound UINT_MOD (@nil Z) ) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_6 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_7 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ (rp = up) ”
.

Definition mpn_lshift_entail_wit_5_off_zero_split_goal_spatial :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n (@nil Z) )
.

Definition mpn_lshift_entail_wit_6_off_pos :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
|--
  EX (l_done: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ ((32 - cnt ) = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up ((n - 1 ) + 1 ) ((off + (n - 1 ) ) + 1 ) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n l_done )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
  &&  “ ((Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n (@nil Z) )
).

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_1 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
.

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_2 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((unsigned_last_nbits ((Z.shiftl (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
.

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_3 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((Z.shiftr (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) (32 - cnt )) = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) )) ”
.

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_4 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ ((Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0) = ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
.

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_5 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ (list_within_bound UINT_MOD (@nil Z) ) ”
.

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_6 :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
.

Definition mpn_lshift_entail_wit_6_off_pos_split_goal_spatial :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
|--
  (UIntArray.seg up 0 ((n - 1 ) + 1 ) ((@sublist Z) (0) (((n - 1 ) + 1 )) (l_up)) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n (@nil Z) )
.

Definition mpn_lshift_entail_wit_7_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = (n - 1 ))) (PreH7 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (l_done = (@nil Z))) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (rp = up)),
  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) n l_done_2 )
.

Definition mpn_lshift_entail_wit_8_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = (n - 1 ))) (PreH7 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (l_done = (@nil Z))) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (rp <> up)),
  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_2: (@list Z)) ,
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_2 )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_entail_wit_9_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (i = (n - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (l_done = (@nil Z))) (PreH11 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done )) (PreH14 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_2 )
.

Definition mpn_lshift_entail_wit_10_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off > 0)) (PreH2 : (rp = (up + (off * sizeof(UINT))))) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (i = (n - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (l_done = (@nil Z))) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i + 1 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i + 1 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_2 )
.

Definition mpn_lshift_entail_wit_11_nonalias_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  (UIntArray.full up n l_up )
  **  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth (i_2 - 1 ) l_up 0)) ”
  &&  “ ((Znth (i_2 - 1 ) l_up 0) <= UINT_MAX) ”
  &&  “ ((Znth (i_2 - 1 ) l_up 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.undef_seg rp 0 ((i_2 - 1 ) + 2 ) )
  **  (UIntArray.seg rp ((i_2 - 1 ) + 2 ) n l_done_3 )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth (i_2 - 1 ) l_up 0)) ”
  &&  “ ((Znth (i_2 - 1 ) l_up 0) <= UINT_MAX) ”
  &&  “ ((Znth (i_2 - 1 ) l_up 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.seg rp ((i_2 - 1 ) + 2 ) n l_done_3 )
).

Definition mpn_lshift_entail_wit_12_inplace_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0)) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) <= UINT_MAX) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 ((i_2 - 1 ) + 2 ) ((@sublist Z) (0) (((i_2 - 1 ) + 2 )) (l_up)) )
  **  (UIntArray.seg up ((i_2 - 1 ) + 2 ) n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0)) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) <= UINT_MAX) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 ((i_2 - 1 ) + 2 ) ((@sublist Z) (0) (((i_2 - 1 ) + 2 )) (l_up)) )
  **  (UIntArray.seg up ((i_2 - 1 ) + 2 ) n l_done_3 )
).

Definition mpn_lshift_entail_wit_13_off_zero_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0)) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) <= UINT_MAX) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 ((i_2 - 1 ) + 2 ) ((@sublist Z) (0) (((i_2 - 1 ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((i_2 - 1 ) + 2 ) n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0)) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) <= UINT_MAX) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 ((i_2 - 1 ) + 2 ) ((@sublist Z) (0) (((i_2 - 1 ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((i_2 - 1 ) + 2 ) n l_done_3 )
).

Definition mpn_lshift_entail_wit_14_off_pos_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0)) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) <= UINT_MAX) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 ((i_2 - 1 ) + 2 ) ((@sublist Z) (0) (((i_2 - 1 ) + 2 )) (l_up)) )
  **  (UIntArray.undef_seg up ((i_2 - 1 ) + 2 ) ((off + (i_2 - 1 ) ) + 2 ) )
  **  (UIntArray.seg rp ((i_2 - 1 ) + 2 ) n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0)) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) <= UINT_MAX) ”
  &&  “ ((Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0) = ((@Znth Z) ((i_2 - 1 )) (l_up) (0))) ”
  &&  “ (0 <= (i_2 - 1 )) ”
  &&  “ (((i_2 - 1 ) + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - ((i_2 - 1 ) + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (((i_2 - 1 ) + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - ((i_2 - 1 ) + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (((i_2 - 1 ) + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 ((i_2 - 1 ) + 2 ) ((@sublist Z) (0) (((i_2 - 1 ) + 2 )) (l_up)) )
  **  (UIntArray.seg rp ((i_2 - 1 ) + 2 ) n l_done_3 )
).

Definition mpn_lshift_entail_wit_15_off_zero_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH9 : (0 <= i)) (PreH10 : ((i + 1 ) < n)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb tnc))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  EX (l_done_2: (@list Z))  (tnc_2: Z)  (i_2: Z)  (low_limb_2: Z)  (retval_2: Z)  (high_limb_2: Z)  (l_done_3: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (i_2 = (n - 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done_2 = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH9 : (0 <= i)) (PreH10 : ((i + 1 ) < n)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb tnc))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (up = rp) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ ((((unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) ) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg rp (i + 1 ) n l_done_2 )
).

Definition mpn_lshift_entail_wit_16_off_pos_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH11 : (0 <= i)) (PreH12 : ((i + 1 ) < n)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH19 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |-> (Z.lor high_limb (Z.shiftr low_limb tnc)))
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  EX (l_done_2: (@list Z))  (tnc_2: Z)  (i_2: Z)  (low_limb_2: Z)  (retval_2: Z)  (high_limb_2: Z)  (l_done_3: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (i_2 = (n - 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done_2 = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i + 1 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : ((Z.lor high_limb (Z.shiftr low_limb tnc)) <= UINT_MAX)) (PreH2 : ((Z.lor high_limb (Z.shiftr low_limb tnc)) >= 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : (off > 0)) (PreH5 : (rp = (up + (off * sizeof(UINT))))) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (tnc = (32 - cnt ))) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (0 <= low_limb)) (PreH11 : (low_limb <= UINT_MAX)) (PreH12 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH13 : (0 <= i)) (PreH14 : ((i + 1 ) < n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH17 : (list_within_bound UINT_MOD l_up )) (PreH18 : (list_within_bound UINT_MOD l_done )) (PreH19 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH20 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH21 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |-> (Z.lor high_limb (Z.shiftr low_limb tnc)))
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ ((((unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) ) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i + 1 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_2 )
).

Definition mpn_lshift_entail_wit_17_inplace_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb tnc))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  EX (l_done_2: (@list Z))  (tnc_2: Z)  (low_limb_2: Z)  (i_2: Z)  (retval_2: Z)  (high_limb_2: Z)  (l_done_3: (@list Z)) ,
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = (n - 1 )) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done_2 = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  TT && emp 
|--
  “ ((((unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) ) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (((@Znth Z) ((n - 1 )) (l_up) (0)) <= UINT_MAX) ”
  &&  “ (0 <= ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (((@app Z) (((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb (32 - cnt )))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) (l_done)))) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((low_limb * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb (32 - cnt )))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) (l_done)) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb (32 - cnt )))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) (l_done)))) = (n - (i + 1 ) )) ”
  &&  emp
).

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_1 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  ((((unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) ) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_2 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_3 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) ))
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_4 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (((@Znth Z) ((n - 1 )) (l_up) (0)) <= UINT_MAX)
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_5 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (0 <= ((@Znth Z) ((n - 1 )) (l_up) (0)))
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_6 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (((@app Z) (((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb (32 - cnt )))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) (l_done)))) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_7 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((low_limb * (Z.pow (2) (cnt)) )) (32)))
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_8 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (list_within_bound UINT_MOD ((@app Z) (((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb (32 - cnt )))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) (l_done)) )
.

Definition mpn_lshift_entail_wit_17_inplace_inv_split_goal_9 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  (((@Zlength Z) (((@app Z) (((@replace_Znth Z) (((i + 1 ) - (i + 1 ) )) ((Z.lor high_limb (Z.shiftr low_limb (32 - cnt )))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) (l_done)))) = (n - (i + 1 ) ))
.

Definition mpn_lshift_entail_wit_18_nonalias_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |-> (Z.lor high_limb (Z.shiftr low_limb tnc)))
  **  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_2: (@list Z))  (tnc_2: Z)  (low_limb_2: Z)  (i_2: Z)  (retval_2: Z)  (high_limb_2: Z)  (l_done_3: (@list Z)) ,
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = (n - 1 )) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done_2 = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.seg rp (i + 1 ) n l_done_3 )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : ((Z.lor high_limb (Z.shiftr low_limb tnc)) <= UINT_MAX)) (PreH2 : ((Z.lor high_limb (Z.shiftr low_limb tnc)) >= 0)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH9 : (0 <= i)) (PreH10 : ((i + 1 ) < n)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (rp <> up)),
  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |-> (Z.lor high_limb (Z.shiftr low_limb tnc)))
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ ((((unsigned_last_nbits ((Z.shiftl low_limb cnt)) (32)) + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= ((@Znth Z) ((n - 1 )) (l_up) (0))) ”
  &&  “ (((@Znth Z) ((n - 1 )) (l_up) (0)) <= UINT_MAX) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ ((((unsigned_last_nbits ((((@Znth Z) ((n - 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)) + ((list_to_Z (UINT_MOD) ((@nil Z))) * UINT_MOD ) ) + ((((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) ((32 - cnt ))) ) * (Z.pow (UINT_MOD) ((n - (n - 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((n - 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.seg rp (i + 1 ) n l_done_2 )
).

Definition mpn_lshift_entail_wit_19_nonalias_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.undef_seg rp 0 1 )
  **  (UIntArray.seg rp 1 n l_done_3 )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.seg rp 1 n l_done_3 )
).

Definition mpn_lshift_entail_wit_20_inplace_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg up 1 n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg up 1 n l_done_3 )
).

Definition mpn_lshift_entail_wit_21_off_zero_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done_3 )
).

Definition mpn_lshift_entail_wit_22_off_pos_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.undef_seg up 1 (off + 1 ) )
  **  (UIntArray.seg rp 1 n l_done_3 )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 <= 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  EX (l_done_3: (@list Z)) ,
  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (i_2 = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_3)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_3 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_3)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done_3 )
).

Definition mpn_lshift_return_wit_1_off_zero_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (i = 0)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  (UIntArray.full up 1 ((@replace_Znth Z) (0) (high_limb) (((@sublist Z) (0) (1) (l_up)))) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up 0 off )
  **  (UIntArray.seg rp 0 n l_out )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (i = 0)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  (UIntArray.full up 1 ((@replace_Znth Z) (0) (high_limb) (((@sublist Z) (0) (1) (l_up)))) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up 0 off )
  **  (UIntArray.seg rp 0 n l_out )
).

Definition mpn_lshift_return_wit_2_off_pos_inv :=
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (i = 0)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> high_limb)
  **  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up 0 off )
  **  (UIntArray.seg rp 0 n l_out )
) \/
(
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (high_limb <= UINT_MAX)) (PreH2 : (high_limb >= 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : (off > 0)) (PreH5 : (rp = (up + (off * sizeof(UINT))))) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (tnc = (32 - cnt ))) (PreH8 : (1 <= cnt)) (PreH9 : (cnt < 32)) (PreH10 : (0 <= low_limb)) (PreH11 : (low_limb <= UINT_MAX)) (PreH12 : (i = 0)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> high_limb)
  **  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up 0 off )
  **  (UIntArray.seg rp 0 n l_out )
).

Definition mpn_lshift_return_wit_3_inplace_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH9 : (list_within_bound UINT_MOD l_up )) (PreH10 : (list_within_bound UINT_MOD l_done )) (PreH11 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH12 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH13 : (rp = up)),
  (UIntArray.full up 1 ((@replace_Znth Z) (0) (high_limb) (((@sublist Z) (0) (1) (l_up)))) )
  **  (UIntArray.seg up 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.full rp n l_out )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH9 : (list_within_bound UINT_MOD l_up )) (PreH10 : (list_within_bound UINT_MOD l_done )) (PreH11 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH12 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH13 : (rp = up)),
  (UIntArray.full up 1 ((@replace_Znth Z) (0) (high_limb) (((@sublist Z) (0) (1) (l_up)))) )
  **  (UIntArray.seg up 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.full rp n l_out )
).

Definition mpn_lshift_return_wit_4_nonalias_inv :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH9 : (list_within_bound UINT_MOD l_up )) (PreH10 : (list_within_bound UINT_MOD l_done )) (PreH11 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH12 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH13 : (rp <> up)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> high_limb)
  **  (UIntArray.seg rp 1 n l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.full rp n l_out )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (high_limb <= UINT_MAX)) (PreH2 : (high_limb >= 0)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (i = 0)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH15 : (rp <> up)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> high_limb)
  **  (UIntArray.seg rp 1 n l_done )
|--
  EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.full rp n l_out )
).

Definition mpn_lshift_partial_solve_wit_1_shifted :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
  **  (UIntArray.undef_seg up n (n + off ) )
|--
  “ (n > 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up )
  **  (UIntArray.undef_seg up n (n + off ) )
.

Definition mpn_lshift_partial_solve_wit_2_off_zero :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off = 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
|--
  “ (n > 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (off = 0) ”
  &&  (((up + ((n - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0))
  **  (UIntArray.missing_i up (n - 1 ) 0 n ((@sublist Z) (0) (n) (l_up)) )
.

Definition mpn_lshift_partial_solve_wit_3_off_pos :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (n > 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (rp = (up + (off * sizeof(UINT))))) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (list_within_bound UINT_MOD l_up )) (PreH9 : (off > 0)),
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
|--
  “ (n > 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (off > 0) ”
  &&  (((up + ((n - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth ((n - 1 ) - 0 ) ((@sublist Z) (0) (n) (l_up)) 0))
  **  (UIntArray.missing_i up (n - 1 ) 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
.

Definition mpn_lshift_partial_solve_wit_4_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
|--
  “ (rp <> up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (((up + ((n - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth (n - 1 ) l_up 0))
  **  (UIntArray.missing_i up (n - 1 ) 0 n l_up )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_lshift_partial_solve_wit_5_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
|--
  “ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (((up + ((n - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth (n - 1 ) l_up 0))
  **  (UIntArray.missing_i up (n - 1 ) 0 n l_up )
.

Definition mpn_lshift_partial_solve_wit_6_nonalias :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
  **  (UIntArray.undef_full rp n )
|--
  “ (rp <> up) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (rp <> up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_partial_solve_wit_7_inplace :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full up n l_up )
|--
  “ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up )
.

Definition mpn_lshift_partial_solve_wit_8_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp = up)),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
|--
  “ (i_2 > 0) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (((up + ((i_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0))
  **  (UIntArray.missing_i up (i_2 - 1 ) 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg up (i_2 + 1 ) n l_done_2 )
.

Definition mpn_lshift_partial_solve_wit_9_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (low_limb_2: Z) (i_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (tnc_2 = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb_2)) (PreH6 : (low_limb_2 <= UINT_MAX)) (PreH7 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp <> up)) (PreH18 : (tnc = (32 - cnt ))) (PreH19 : (1 <= cnt)) (PreH20 : (cnt < 32)) (PreH21 : (0 <= low_limb)) (PreH22 : (low_limb <= UINT_MAX)) (PreH23 : (i = (n - 1 ))) (PreH24 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH33 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH34 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH35 : (rp <> up)),
  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
  **  (UIntArray.full up n l_up )
|--
  “ (i_2 > 0) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb_2) ”
  &&  “ (low_limb_2 <= UINT_MAX) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (((up + ((i_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth (i_2 - 1 ) l_up 0))
  **  (UIntArray.missing_i up (i_2 - 1 ) 0 n l_up )
  **  (UIntArray.undef_seg rp 0 (i_2 + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
.

Definition mpn_lshift_partial_solve_wit_10_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc_2 = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done_2 )) (PreH13 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH14 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH15 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (off = 0)) (PreH18 : (rp = up)) (PreH19 : (tnc = (32 - cnt ))) (PreH20 : (1 <= cnt)) (PreH21 : (cnt < 32)) (PreH22 : (i = (n - 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (((@Zlength Z) (l_up)) = n)) (PreH26 : (l_done = (@nil Z))) (PreH27 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_up )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH31 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH32 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH33 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ (i_2 > 0) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (((up + ((i_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0))
  **  (UIntArray.missing_i up (i_2 - 1 ) 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
.

Definition mpn_lshift_partial_solve_wit_11_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (i: Z) (low_limb: Z) (retval: Z) (high_limb: Z) (l_done_2: (@list Z)) (tnc_2: Z) (i_2: Z) (low_limb_2: Z) (retval_2: Z) (high_limb_2: Z)  (PreH1 : (i_2 > 0)) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc_2 = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done_2 )) (PreH14 : (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0)))) (PreH15 : (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) ))) (PreH16 : (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH18 : (off > 0)) (PreH19 : (rp = (up + (off * sizeof(UINT))))) (PreH20 : ((n + off ) <= INT_MAX)) (PreH21 : (tnc = (32 - cnt ))) (PreH22 : (1 <= cnt)) (PreH23 : (cnt < 32)) (PreH24 : (i = (n - 1 ))) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (((@Zlength Z) (l_up)) = n)) (PreH28 : (l_done = (@nil Z))) (PreH29 : (((@Zlength Z) (l_done)) = (n - (i + 1 ) ))) (PreH30 : (list_within_bound UINT_MOD l_up )) (PreH31 : (list_within_bound UINT_MOD l_done )) (PreH32 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH33 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH34 : (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH35 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
|--
  “ (i_2 > 0) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc_2 = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - (i_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (low_limb_2 = ((@Znth Z) (i_2) (l_up) (0))) ”
  &&  “ (retval_2 = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc_2)) )) ”
  &&  “ (high_limb_2 = (unsigned_last_nbits ((((@Znth Z) (i_2) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb_2 + ((list_to_Z (UINT_MOD) (l_done_2)) * UINT_MOD ) ) + (retval_2 * (Z.pow (UINT_MOD) ((n - i_2 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i_2) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (i = (n - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (l_done = (@nil Z)) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) (i) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - i ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (i) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (((up + ((i_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth ((i_2 - 1 ) - 0 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) 0))
  **  (UIntArray.missing_i up (i_2 - 1 ) 0 (i_2 + 1 ) ((@sublist Z) (0) ((i_2 + 1 )) (l_up)) )
  **  (UIntArray.undef_seg up (i_2 + 1 ) ((off + i_2 ) + 1 ) )
  **  (UIntArray.seg rp (i_2 + 1 ) n l_done_2 )
.

Definition mpn_lshift_partial_solve_wit_12_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  (UIntArray.undef_seg rp 0 (i + 2 ) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((i + 1 ) >= 0) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (UIntArray.undef_seg rp 0 (i + 2 ) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_partial_solve_wit_13_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  “ (up = up) ”
  &&  “ ((i + 1 ) >= 0) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  ((( &( "rp" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg up (i + 2 ) n l_done )
.

Definition mpn_lshift_partial_solve_wit_14_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH9 : (0 <= i)) (PreH10 : ((i + 1 ) < n)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (up = up) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  ((( &( "rp" ) )) # Ptr  |-> up)
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
.

Definition mpn_lshift_partial_solve_wit_15_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off > 0)) (PreH2 : (rp = (up + (off * sizeof(UINT))))) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= low_limb)) (PreH8 : (low_limb <= UINT_MAX)) (PreH9 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH10 : (0 <= i)) (PreH11 : ((i + 1 ) < n)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 2 ) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 2 ) )
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
.

Definition mpn_lshift_partial_solve_wit_16_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (off = 0)) (PreH3 : (rp = up)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= low_limb)) (PreH8 : (low_limb <= UINT_MAX)) (PreH9 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH10 : (0 <= i)) (PreH11 : ((i + 1 ) < n)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH18 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (((up + ((i + 1 ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i up (i + 1 ) (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
.

Definition mpn_lshift_partial_solve_wit_17_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (rp = (up + (off * sizeof(UINT))))) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH11 : (0 <= i)) (PreH12 : ((i + 1 ) < n)) (PreH13 : (((@Zlength Z) (l_up)) = n)) (PreH14 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH15 : (list_within_bound UINT_MOD l_up )) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH18 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH19 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))),
  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
|--
  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
.

Definition mpn_lshift_partial_solve_wit_18_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (tnc = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb)) (PreH6 : (low_limb <= UINT_MAX)) (PreH7 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done )) (PreH14 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH15 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH17 : (rp = up)),
  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg up (i + 2 ) n l_done )
|--
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (((up + ((i + 1 ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i up (i + 1 ) (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
  **  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 2 ) n l_done )
.

Definition mpn_lshift_partial_solve_wit_19_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (low_limb = ((@Znth Z) (i) (l_up) (0)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - (i + 2 ) ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32)))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) ))) (PreH16 : (rp <> up)),
  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (low_limb = ((@Znth Z) (i) (l_up) (0))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (i + 2 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (high_limb = (unsigned_last_nbits ((((@Znth Z) ((i + 1 )) (l_up) (0)) * (Z.pow (2) (cnt)) )) (32))) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) ((n - (i + 1 ) ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) ((i + 1 )) (n) (l_up)))) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (((rp + ((i + 1 ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.seg rp (i + 2 ) n l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_partial_solve_wit_20_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH9 : (list_within_bound UINT_MOD l_up )) (PreH10 : (list_within_bound UINT_MOD l_done )) (PreH11 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH12 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH13 : (rp <> up)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.undef_seg rp 0 1 )
  **  (UIntArray.seg rp 1 n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (0 = 0) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.undef_seg rp 0 1 )
  **  (UIntArray.seg rp 1 n l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_partial_solve_wit_21_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (tnc = (32 - cnt ))) (PreH2 : (1 <= cnt)) (PreH3 : (cnt < 32)) (PreH4 : (0 <= low_limb)) (PreH5 : (low_limb <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (((@Zlength Z) (l_up)) = n)) (PreH8 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH9 : (list_within_bound UINT_MOD l_up )) (PreH10 : (list_within_bound UINT_MOD l_done )) (PreH11 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH12 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH13 : (rp = up)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg up 1 n l_done )
|--
  “ (up = up) ”
  &&  “ (0 = 0) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg up 1 n l_done )
.

Definition mpn_lshift_partial_solve_wit_22_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off = 0)) (PreH2 : (rp = up)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (i = 0)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  “ (up = up) ”
  &&  “ (0 = 0) ”
  &&  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  ((( &( "rp" ) )) # Ptr  |-> up)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
.

Definition mpn_lshift_partial_solve_wit_23_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (off > 0)) (PreH2 : (rp = (up + (off * sizeof(UINT))))) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (tnc = (32 - cnt ))) (PreH5 : (1 <= cnt)) (PreH6 : (cnt < 32)) (PreH7 : (0 <= low_limb)) (PreH8 : (low_limb <= UINT_MAX)) (PreH9 : (i = 0)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH12 : (list_within_bound UINT_MOD l_up )) (PreH13 : (list_within_bound UINT_MOD l_done )) (PreH14 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH15 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.undef_seg up 1 (off + 1 ) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 = 0) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  ((( &( "i" ) )) # Int  |-> 0)
  **  (UIntArray.undef_seg up 1 (off + 1 ) )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
.

Definition mpn_lshift_partial_solve_wit_24_off_zero_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (0 = 0)) (PreH3 : (off = 0)) (PreH4 : (rp = up)) (PreH5 : (tnc = (32 - cnt ))) (PreH6 : (1 <= cnt)) (PreH7 : (cnt < 32)) (PreH8 : (0 <= low_limb)) (PreH9 : (low_limb <= UINT_MAX)) (PreH10 : (i = 0)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH16 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  “ (off = 0) ”
  &&  “ (rp = up) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (((up + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i up 0 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
.

Definition mpn_lshift_partial_solve_wit_25_off_pos_inv :=
forall (l_up: (@list Z)) (off: Z) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (0 = 0)) (PreH3 : (off > 0)) (PreH4 : (rp = (up + (off * sizeof(UINT))))) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (tnc = (32 - cnt ))) (PreH7 : (1 <= cnt)) (PreH8 : (cnt < 32)) (PreH9 : (0 <= low_limb)) (PreH10 : (low_limb <= UINT_MAX)) (PreH11 : (i = 0)) (PreH12 : (((@Zlength Z) (l_up)) = n)) (PreH13 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH17 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))),
  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.undef_seg rp 0 1 )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
|--
  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (((rp + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg rp 1 n l_done )
.

Definition mpn_lshift_partial_solve_wit_26_inplace_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (up = up)) (PreH2 : (0 = 0)) (PreH3 : (tnc = (32 - cnt ))) (PreH4 : (1 <= cnt)) (PreH5 : (cnt < 32)) (PreH6 : (0 <= low_limb)) (PreH7 : (low_limb <= UINT_MAX)) (PreH8 : (i = 0)) (PreH9 : (((@Zlength Z) (l_up)) = n)) (PreH10 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH11 : (list_within_bound UINT_MOD l_up )) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH14 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH15 : (rp = up)),
  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg up 1 n l_done )
|--
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp = up) ”
  &&  (((up + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i up 0 0 1 ((@sublist Z) (0) (1) (l_up)) )
  **  (UIntArray.seg up 1 n l_done )
.

Definition mpn_lshift_partial_solve_wit_27_nonalias_inv :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (cnt: Z) (l_done: (@list Z)) (tnc: Z) (low_limb: Z) (i: Z) (retval: Z) (high_limb: Z)  (PreH1 : (0 = 0)) (PreH2 : (tnc = (32 - cnt ))) (PreH3 : (1 <= cnt)) (PreH4 : (cnt < 32)) (PreH5 : (0 <= low_limb)) (PreH6 : (low_limb <= UINT_MAX)) (PreH7 : (i = 0)) (PreH8 : (((@Zlength Z) (l_up)) = n)) (PreH9 : (((@Zlength Z) (l_done)) = (n - 1 ))) (PreH10 : (list_within_bound UINT_MOD l_up )) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) ))) (PreH13 : (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) ))) (PreH14 : (rp <> up)),
  (UIntArray.undef_seg rp 0 1 )
  **  (UIntArray.seg rp 1 n l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (tnc = (32 - cnt )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (0 <= low_limb) ”
  &&  “ (low_limb <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (retval = (((@Znth Z) ((n - 1 )) (l_up) (0)) ÷ (Z.pow (2) (tnc)) )) ”
  &&  “ (((high_limb + ((list_to_Z (UINT_MOD) (l_done)) * UINT_MOD ) ) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  “ (rp <> up) ”
  &&  (((rp + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.seg rp 1 n l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_which_implies_wit_1 :=
(
forall (l_up: (@list Z)) (off: Z) (n: Z) (up: Z) ,
  (UIntArray.full up n l_up )
  **  (UIntArray.undef_seg up n (n + off ) )
|--
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.undef_seg up n (n + off ) )
) \/
(
forall (l_up: (@list Z)) (n: Z) (up: Z) ,
  (UIntArray.full up n l_up )
|--
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
).

Definition mpn_lshift_which_implies_wit_1_split_goal_spatial :=
forall (l_up: (@list Z)) (n: Z) (up: Z) ,
  (UIntArray.full up n l_up )
|--
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
.

Definition mpn_lshift_which_implies_wit_2 :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z)  (PreH1 : (rp <> up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)),
  (UIntArray.undef_full rp n )
  **  (UIntArray.full up n l_up )
|--
  “ (rp <> up) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  (UIntArray.undef_seg rp 0 n )
  **  (UIntArray.seg rp n n (@nil Z) )
  **  (UIntArray.full up n l_up )
.

Definition mpn_lshift_which_implies_wit_3 :=
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)),
  (UIntArray.full up n l_up )
|--
  “ (rp = up) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
  **  (UIntArray.seg up n n (@nil Z) )
) \/
(
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)),
  (UIntArray.full up n l_up )
|--
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
).

Definition mpn_lshift_which_implies_wit_3_split_goal_spatial :=
forall (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z)  (PreH1 : (rp = up)) (PreH2 : (n > 0)) (PreH3 : (((@Zlength Z) (l_up)) = n)),
  (UIntArray.full up n l_up )
|--
  (UIntArray.seg up 0 n ((@sublist Z) (0) (n) (l_up)) )
.

Definition mpn_lshift_which_implies_wit_4 :=
forall (rp: Z) (n: Z) (i: Z)  (PreH1 : ((i + 1 ) >= 0)) (PreH2 : ((i + 2 ) <= n)),
  (UIntArray.undef_seg rp 0 (i + 2 ) )
|--
  (UIntArray.undef_seg rp 0 (i + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
.

Definition mpn_lshift_which_implies_wit_5 :=
(
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : ((i + 1 ) >= 0)) (PreH3 : ((i + 2 ) <= n)),
  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
|--
  “ (rp = up) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : ((i + 1 ) >= 0)) (PreH3 : ((i + 2 ) <= n)),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((i + 2 )) (l_up)) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l_up))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (0) ((i + 1 )) (l_up)))) = ((i + 1 ) - 0 )) ”
  &&  emp
).

Definition mpn_lshift_which_implies_wit_5_split_goal_1 :=
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : ((i + 1 ) >= 0)) (PreH3 : ((i + 2 ) <= n)),
  (((@sublist Z) (0) ((i + 2 )) (l_up)) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l_up))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))))
.

Definition mpn_lshift_which_implies_wit_5_split_goal_2 :=
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : ((i + 1 ) >= 0)) (PreH3 : ((i + 2 ) <= n)),
  (((@Zlength Z) (((@sublist Z) (0) ((i + 1 )) (l_up)))) = ((i + 1 ) - 0 ))
.

Definition mpn_lshift_which_implies_wit_6 :=
(
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : (0 <= i)) (PreH3 : ((i + 1 ) < n)),
  (UIntArray.seg up 0 (i + 2 ) ((@sublist Z) (0) ((i + 2 )) (l_up)) )
|--
  “ (rp = up) ”
  &&  (UIntArray.seg up 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l_up)) )
  **  (UIntArray.seg up (i + 1 ) (i + 2 ) ((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)) )
) \/
(
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : (0 <= i)) (PreH3 : ((i + 1 ) < n)),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((i + 2 )) (l_up)) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l_up))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up))))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (0) ((i + 1 )) (l_up)))) = ((i + 1 ) - 0 )) ”
  &&  emp
).

Definition mpn_lshift_which_implies_wit_6_split_goal_1 :=
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : (0 <= i)) (PreH3 : ((i + 1 ) < n)),
  (((@sublist Z) (0) ((i + 2 )) (l_up)) = ((@app Z) (((@sublist Z) (0) ((i + 1 )) (l_up))) (((@sublist Z) ((i + 1 )) ((i + 2 )) (l_up)))))
.

Definition mpn_lshift_which_implies_wit_6_split_goal_2 :=
forall (l_up: (@list Z)) (up: Z) (n: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : (0 <= i)) (PreH3 : ((i + 1 ) < n)),
  (((@Zlength Z) (((@sublist Z) (0) ((i + 1 )) (l_up)))) = ((i + 1 ) - 0 ))
.

Definition mpn_lshift_which_implies_wit_7 :=
(
forall (off: Z) (rp: Z) (up: Z) (n: Z) (i: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= i)) (PreH4 : ((i + 1 ) < n)),
  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 2 ) )
|--
  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
) \/
(
forall (off: Z) (rp: Z) (up: Z) (n: Z) (i: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= i)) (PreH4 : ((i + 1 ) < n)),
  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 2 ) )
|--
  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
).

Definition mpn_lshift_which_implies_wit_7_split_goal_spatial :=
forall (off: Z) (rp: Z) (up: Z) (n: Z) (i: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= i)) (PreH4 : ((i + 1 ) < n)),
  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 2 ) )
|--
  (UIntArray.undef_seg up (i + 2 ) ((off + i ) + 1 ) )
  **  (UIntArray.undef_seg rp (i + 1 ) (i + 2 ) )
.

Definition mpn_lshift_which_implies_wit_8 :=
forall (rp: Z) (i: Z)  (PreH1 : (i = 0)),
  (UIntArray.undef_seg rp 0 1 )
|--
  “ (i = 0) ”
  &&  (UIntArray.undef_seg rp 0 1 )
.

Definition mpn_lshift_which_implies_wit_9 :=
forall (l_up: (@list Z)) (up: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : (i = 0)),
  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
|--
  “ (rp = up) ”
  &&  “ (i = 0) ”
  &&  (UIntArray.seg rp 0 1 ((@sublist Z) (0) (1) (l_up)) )
.

Definition mpn_lshift_which_implies_wit_10 :=
forall (l_up: (@list Z)) (up: Z) (rp: Z) (i: Z)  (PreH1 : (rp = up)) (PreH2 : (i = 0)),
  (UIntArray.seg up 0 1 ((@sublist Z) (0) (1) (l_up)) )
|--
  “ (rp = up) ”
  &&  “ (i = 0) ”
  &&  (UIntArray.seg rp 0 1 ((@sublist Z) (0) (1) (l_up)) )
.

Definition mpn_lshift_which_implies_wit_11 :=
(
forall (off: Z) (rp: Z) (up: Z) (i: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (i = 0)),
  (UIntArray.undef_seg up 1 (off + 1 ) )
|--
  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (i = 0) ”
  &&  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.undef_seg rp 0 1 )
) \/
(
forall (off: Z) (rp: Z) (up: Z) (i: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (i = 0)),
  (UIntArray.undef_seg up 1 (off + 1 ) )
|--
  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.undef_seg rp 0 1 )
).

Definition mpn_lshift_which_implies_wit_11_split_goal_spatial :=
forall (off: Z) (rp: Z) (up: Z) (i: Z)  (PreH1 : (rp = (up + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (i = 0)),
  (UIntArray.undef_seg up 1 (off + 1 ) )
|--
  (UIntArray.undef_seg up 1 off )
  **  (UIntArray.undef_seg rp 0 1 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_lshift_safety_wit_1_shifted : mpn_lshift_safety_wit_1_shifted.
Axiom proof_of_mpn_lshift_safety_wit_2_off_zero : mpn_lshift_safety_wit_2_off_zero.
Axiom proof_of_mpn_lshift_safety_wit_3_off_pos : mpn_lshift_safety_wit_3_off_pos.
Axiom proof_of_mpn_lshift_safety_wit_4_nonalias : mpn_lshift_safety_wit_4_nonalias.
Axiom proof_of_mpn_lshift_safety_wit_5_inplace : mpn_lshift_safety_wit_5_inplace.
Axiom proof_of_mpn_lshift_safety_wit_6_off_zero : mpn_lshift_safety_wit_6_off_zero.
Axiom proof_of_mpn_lshift_safety_wit_7_off_zero : mpn_lshift_safety_wit_7_off_zero.
Axiom proof_of_mpn_lshift_safety_wit_8_off_pos : mpn_lshift_safety_wit_8_off_pos.
Axiom proof_of_mpn_lshift_safety_wit_9_off_pos : mpn_lshift_safety_wit_9_off_pos.
Axiom proof_of_mpn_lshift_safety_wit_10_nonalias : mpn_lshift_safety_wit_10_nonalias.
Axiom proof_of_mpn_lshift_safety_wit_11_nonalias : mpn_lshift_safety_wit_11_nonalias.
Axiom proof_of_mpn_lshift_safety_wit_12_inplace : mpn_lshift_safety_wit_12_inplace.
Axiom proof_of_mpn_lshift_safety_wit_13_inplace : mpn_lshift_safety_wit_13_inplace.
Axiom proof_of_mpn_lshift_safety_wit_14_off_zero : mpn_lshift_safety_wit_14_off_zero.
Axiom proof_of_mpn_lshift_safety_wit_15_off_pos : mpn_lshift_safety_wit_15_off_pos.
Axiom proof_of_mpn_lshift_safety_wit_16_nonalias : mpn_lshift_safety_wit_16_nonalias.
Axiom proof_of_mpn_lshift_safety_wit_17_inplace : mpn_lshift_safety_wit_17_inplace.
Axiom proof_of_mpn_lshift_safety_wit_18_off_zero : mpn_lshift_safety_wit_18_off_zero.
Axiom proof_of_mpn_lshift_safety_wit_19_off_pos : mpn_lshift_safety_wit_19_off_pos.
Axiom proof_of_mpn_lshift_safety_wit_20_nonalias : mpn_lshift_safety_wit_20_nonalias.
Axiom proof_of_mpn_lshift_safety_wit_21_inplace : mpn_lshift_safety_wit_21_inplace.
Axiom proof_of_mpn_lshift_safety_wit_22_inplace_inv : mpn_lshift_safety_wit_22_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_23_nonalias_inv : mpn_lshift_safety_wit_23_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_24_off_zero_inv : mpn_lshift_safety_wit_24_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_25_off_pos_inv : mpn_lshift_safety_wit_25_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_26_inplace_inv : mpn_lshift_safety_wit_26_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_27_inplace_inv : mpn_lshift_safety_wit_27_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_28_nonalias_inv : mpn_lshift_safety_wit_28_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_29_nonalias_inv : mpn_lshift_safety_wit_29_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_30_off_zero_inv : mpn_lshift_safety_wit_30_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_31_off_zero_inv : mpn_lshift_safety_wit_31_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_32_off_pos_inv : mpn_lshift_safety_wit_32_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_33_off_pos_inv : mpn_lshift_safety_wit_33_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_34_nonalias_inv : mpn_lshift_safety_wit_34_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_35_inplace_inv : mpn_lshift_safety_wit_35_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_36_off_pos_inv : mpn_lshift_safety_wit_36_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_37_off_zero_inv : mpn_lshift_safety_wit_37_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_38_off_zero_inv : mpn_lshift_safety_wit_38_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_39_off_pos_inv : mpn_lshift_safety_wit_39_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_40_inplace_inv : mpn_lshift_safety_wit_40_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_41_nonalias_inv : mpn_lshift_safety_wit_41_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_42_off_zero_inv : mpn_lshift_safety_wit_42_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_43_off_pos_inv : mpn_lshift_safety_wit_43_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_44_inplace_inv : mpn_lshift_safety_wit_44_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_45_nonalias_inv : mpn_lshift_safety_wit_45_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_46_off_zero_inv : mpn_lshift_safety_wit_46_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_47_off_pos_inv : mpn_lshift_safety_wit_47_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_48_inplace_inv : mpn_lshift_safety_wit_48_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_49_nonalias_inv : mpn_lshift_safety_wit_49_nonalias_inv.
Axiom proof_of_mpn_lshift_safety_wit_50_off_zero_inv : mpn_lshift_safety_wit_50_off_zero_inv.
Axiom proof_of_mpn_lshift_safety_wit_51_off_pos_inv : mpn_lshift_safety_wit_51_off_pos_inv.
Axiom proof_of_mpn_lshift_safety_wit_52_inplace_inv : mpn_lshift_safety_wit_52_inplace_inv.
Axiom proof_of_mpn_lshift_safety_wit_53_nonalias_inv : mpn_lshift_safety_wit_53_nonalias_inv.
Axiom proof_of_mpn_lshift_entail_wit_1_nonalias : mpn_lshift_entail_wit_1_nonalias.
Axiom proof_of_mpn_lshift_entail_wit_2_inplace : mpn_lshift_entail_wit_2_inplace.
Axiom proof_of_mpn_lshift_entail_wit_3_nonalias : mpn_lshift_entail_wit_3_nonalias.
Axiom proof_of_mpn_lshift_entail_wit_4_inplace : mpn_lshift_entail_wit_4_inplace.
Axiom proof_of_mpn_lshift_entail_wit_5_off_zero : mpn_lshift_entail_wit_5_off_zero.
Axiom proof_of_mpn_lshift_entail_wit_6_off_pos : mpn_lshift_entail_wit_6_off_pos.
Axiom proof_of_mpn_lshift_entail_wit_7_inplace_inv : mpn_lshift_entail_wit_7_inplace_inv.
Axiom proof_of_mpn_lshift_entail_wit_8_nonalias_inv : mpn_lshift_entail_wit_8_nonalias_inv.
Axiom proof_of_mpn_lshift_entail_wit_9_off_zero_inv : mpn_lshift_entail_wit_9_off_zero_inv.
Axiom proof_of_mpn_lshift_entail_wit_10_off_pos_inv : mpn_lshift_entail_wit_10_off_pos_inv.
Axiom proof_of_mpn_lshift_entail_wit_11_nonalias_inv : mpn_lshift_entail_wit_11_nonalias_inv.
Axiom proof_of_mpn_lshift_entail_wit_12_inplace_inv : mpn_lshift_entail_wit_12_inplace_inv.
Axiom proof_of_mpn_lshift_entail_wit_13_off_zero_inv : mpn_lshift_entail_wit_13_off_zero_inv.
Axiom proof_of_mpn_lshift_entail_wit_14_off_pos_inv : mpn_lshift_entail_wit_14_off_pos_inv.
Axiom proof_of_mpn_lshift_entail_wit_15_off_zero_inv : mpn_lshift_entail_wit_15_off_zero_inv.
Axiom proof_of_mpn_lshift_entail_wit_16_off_pos_inv : mpn_lshift_entail_wit_16_off_pos_inv.
Axiom proof_of_mpn_lshift_entail_wit_17_inplace_inv : mpn_lshift_entail_wit_17_inplace_inv.
Axiom proof_of_mpn_lshift_entail_wit_18_nonalias_inv : mpn_lshift_entail_wit_18_nonalias_inv.
Axiom proof_of_mpn_lshift_entail_wit_19_nonalias_inv : mpn_lshift_entail_wit_19_nonalias_inv.
Axiom proof_of_mpn_lshift_entail_wit_20_inplace_inv : mpn_lshift_entail_wit_20_inplace_inv.
Axiom proof_of_mpn_lshift_entail_wit_21_off_zero_inv : mpn_lshift_entail_wit_21_off_zero_inv.
Axiom proof_of_mpn_lshift_entail_wit_22_off_pos_inv : mpn_lshift_entail_wit_22_off_pos_inv.
Axiom proof_of_mpn_lshift_return_wit_1_off_zero_inv : mpn_lshift_return_wit_1_off_zero_inv.
Axiom proof_of_mpn_lshift_return_wit_2_off_pos_inv : mpn_lshift_return_wit_2_off_pos_inv.
Axiom proof_of_mpn_lshift_return_wit_3_inplace_inv : mpn_lshift_return_wit_3_inplace_inv.
Axiom proof_of_mpn_lshift_return_wit_4_nonalias_inv : mpn_lshift_return_wit_4_nonalias_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_1_shifted : mpn_lshift_partial_solve_wit_1_shifted.
Axiom proof_of_mpn_lshift_partial_solve_wit_2_off_zero : mpn_lshift_partial_solve_wit_2_off_zero.
Axiom proof_of_mpn_lshift_partial_solve_wit_3_off_pos : mpn_lshift_partial_solve_wit_3_off_pos.
Axiom proof_of_mpn_lshift_partial_solve_wit_4_nonalias : mpn_lshift_partial_solve_wit_4_nonalias.
Axiom proof_of_mpn_lshift_partial_solve_wit_5_inplace : mpn_lshift_partial_solve_wit_5_inplace.
Axiom proof_of_mpn_lshift_partial_solve_wit_6_nonalias : mpn_lshift_partial_solve_wit_6_nonalias.
Axiom proof_of_mpn_lshift_partial_solve_wit_7_inplace : mpn_lshift_partial_solve_wit_7_inplace.
Axiom proof_of_mpn_lshift_partial_solve_wit_8_inplace_inv : mpn_lshift_partial_solve_wit_8_inplace_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_9_nonalias_inv : mpn_lshift_partial_solve_wit_9_nonalias_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_10_off_zero_inv : mpn_lshift_partial_solve_wit_10_off_zero_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_11_off_pos_inv : mpn_lshift_partial_solve_wit_11_off_pos_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_12_nonalias_inv : mpn_lshift_partial_solve_wit_12_nonalias_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_13_inplace_inv : mpn_lshift_partial_solve_wit_13_inplace_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_14_off_zero_inv : mpn_lshift_partial_solve_wit_14_off_zero_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_15_off_pos_inv : mpn_lshift_partial_solve_wit_15_off_pos_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_16_off_zero_inv : mpn_lshift_partial_solve_wit_16_off_zero_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_17_off_pos_inv : mpn_lshift_partial_solve_wit_17_off_pos_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_18_inplace_inv : mpn_lshift_partial_solve_wit_18_inplace_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_19_nonalias_inv : mpn_lshift_partial_solve_wit_19_nonalias_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_20_nonalias_inv : mpn_lshift_partial_solve_wit_20_nonalias_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_21_inplace_inv : mpn_lshift_partial_solve_wit_21_inplace_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_22_off_zero_inv : mpn_lshift_partial_solve_wit_22_off_zero_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_23_off_pos_inv : mpn_lshift_partial_solve_wit_23_off_pos_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_24_off_zero_inv : mpn_lshift_partial_solve_wit_24_off_zero_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_25_off_pos_inv : mpn_lshift_partial_solve_wit_25_off_pos_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_26_inplace_inv : mpn_lshift_partial_solve_wit_26_inplace_inv.
Axiom proof_of_mpn_lshift_partial_solve_wit_27_nonalias_inv : mpn_lshift_partial_solve_wit_27_nonalias_inv.
Axiom proof_of_mpn_lshift_which_implies_wit_1 : mpn_lshift_which_implies_wit_1.
Axiom proof_of_mpn_lshift_which_implies_wit_2 : mpn_lshift_which_implies_wit_2.
Axiom proof_of_mpn_lshift_which_implies_wit_3 : mpn_lshift_which_implies_wit_3.
Axiom proof_of_mpn_lshift_which_implies_wit_4 : mpn_lshift_which_implies_wit_4.
Axiom proof_of_mpn_lshift_which_implies_wit_5 : mpn_lshift_which_implies_wit_5.
Axiom proof_of_mpn_lshift_which_implies_wit_6 : mpn_lshift_which_implies_wit_6.
Axiom proof_of_mpn_lshift_which_implies_wit_7 : mpn_lshift_which_implies_wit_7.
Axiom proof_of_mpn_lshift_which_implies_wit_8 : mpn_lshift_which_implies_wit_8.
Axiom proof_of_mpn_lshift_which_implies_wit_9 : mpn_lshift_which_implies_wit_9.
Axiom proof_of_mpn_lshift_which_implies_wit_10 : mpn_lshift_which_implies_wit_10.
Axiom proof_of_mpn_lshift_which_implies_wit_11 : mpn_lshift_which_implies_wit_11.

End VC_Correct.
