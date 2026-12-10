From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_mul.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (l_src: (@list Z)),
ALL (l_vp: (@list Z)),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as un), ((_ as vp), (_ as vn))))) =>
  (“ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  (UIntArray.undef_full rp (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )))
  (fun '((_ as rp), ((_ as up), ((_ as un), ((_ as vp), (_ as vn))))) retval =>
  (EX (l_out: (@list Z))  (val_out: Z) ,
  “ (((@Zlength Z) (l_out)) = (un + vn )) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_out)) = val_out) ”
  &&  “ (val_out = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (l_vp)) )) ”
  &&  (UIntArray.full rp (un + vn ) l_out )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )))
  F.
End mpn_mul.
Module mpn_addmul_1.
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
  &&  “ ((val_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_rp)) + ((list_to_Z (UINT_MOD) (l_up)) * vl ) )) ”
  &&  (UIntArray.full rp n l_out )
  **  (UIntArray.full up n l_up )))
  F.
End mpn_addmul_1.
Module mpn_mul_1.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) retval =>
  (EX (l': (@list Z))  (val': Z) ,
  “ (((@Zlength Z) (l')) = n) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.full rp n l' )))
  F.
End mpn_mul_1.
End Specs.

Module FnPtrSpec.
Module mpn_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_mul" ) ) Specs.mpn_mul.default.
End mpn_mul.
Module mpn_addmul_1.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_addmul_1" ) ) Specs.mpn_addmul_1.default.
End mpn_addmul_1.
Module mpn_mul_1.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_mul_1" ) ) Specs.mpn_mul_1.default.
End mpn_mul_1.
End FnPtrSpec.

(*----- Function mpn_mul -----*)

Definition mpn_mul_safety_wit_1 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : ((un + vn ) <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_src)) = un)) (PreH6 : (((@Zlength Z) (l_vp)) = vn)) (PreH7 : (list_within_bound UINT_MOD l_src )) (PreH8 : (list_within_bound UINT_MOD l_vp )) (PreH9 : (0 <= (Znth 0 l_vp 0))) (PreH10 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "vp" ) )) # Ptr  |-> vp)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "vn" ) )) # Int  |-> vn)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "vl" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "rp_i" ) )) # Ptr  |->_)
  **  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_mul_safety_wit_2 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (retval: Z) (l': (@list Z)) (val': Z)  (PreH1 : (((@Zlength Z) (l')) = un)) (PreH2 : (list_within_bound UINT_MOD l' )) (PreH3 : ((list_to_Z (UINT_MOD) (l')) = val')) (PreH4 : ((val' + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_src)) * (Znth 0 l_vp 0) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : ((un + vn ) <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_src)) = un)) (PreH10 : (((@Zlength Z) (l_vp)) = vn)) (PreH11 : (list_within_bound UINT_MOD l_src )) (PreH12 : (list_within_bound UINT_MOD l_vp )) (PreH13 : (0 <= (Znth 0 l_vp 0))) (PreH14 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  (UIntArray.full rp (un + 1 ) ((@app Z) (l') (((@cons Z) (retval) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (un + 1 ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "vp" ) )) # Ptr  |-> vp)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "vn" ) )) # Int  |-> vn)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "vl" ) )) # UInt  |-> (Znth 0 l_vp 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "rp_i" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_mul_safety_wit_3 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z) (retval: Z) (l_out: (@list Z)) (val_out: Z)  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : ((list_to_Z (UINT_MOD) (l_out)) = val_out)) (PreH4 : ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : (un <= INT_MAX)) (PreH9 : ((un + vn ) <= INT_MAX)) (PreH10 : (1 <= i)) (PreH11 : (i < vn)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : (0 <= vl)) (PreH15 : (vl <= UINT_MAX)) (PreH16 : (((@Zlength Z) (l_low)) = i)) (PreH17 : (((@Zlength Z) (l_mid)) = un)) (PreH18 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH19 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH20 : (((@Zlength Z) (l_src)) = un)) (PreH21 : (((@Zlength Z) (l_vp)) = vn)) (PreH22 : (list_within_bound UINT_MOD l_done )) (PreH23 : (list_within_bound UINT_MOD l_low )) (PreH24 : (list_within_bound UINT_MOD l_mid )) (PreH25 : (list_within_bound UINT_MOD l_src )) (PreH26 : (list_within_bound UINT_MOD l_vp )) (PreH27 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH28 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH29 : (vl = (Znth i l_vp 0))),
  (UIntArray.full rp_i un l_out )
  **  (UIntArray.full up un l_src )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "vp" ) )) # Ptr  |-> vp)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "vn" ) )) # Int  |-> vn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "rp_i" ) )) # Ptr  |-> rp_i)
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full vp vn l_vp )
|--
  “ ((i + un ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + un )) ”
.

Definition mpn_mul_safety_wit_4 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z) (retval: Z) (l_out: (@list Z)) (val_out: Z)  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : ((list_to_Z (UINT_MOD) (l_out)) = val_out)) (PreH4 : ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : (un <= INT_MAX)) (PreH9 : ((un + vn ) <= INT_MAX)) (PreH10 : (1 <= i)) (PreH11 : (i < vn)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : (0 <= vl)) (PreH15 : (vl <= UINT_MAX)) (PreH16 : (((@Zlength Z) (l_low)) = i)) (PreH17 : (((@Zlength Z) (l_mid)) = un)) (PreH18 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH19 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH20 : (((@Zlength Z) (l_src)) = un)) (PreH21 : (((@Zlength Z) (l_vp)) = vn)) (PreH22 : (list_within_bound UINT_MOD l_done )) (PreH23 : (list_within_bound UINT_MOD l_low )) (PreH24 : (list_within_bound UINT_MOD l_mid )) (PreH25 : (list_within_bound UINT_MOD l_src )) (PreH26 : (list_within_bound UINT_MOD l_vp )) (PreH27 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH28 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH29 : (vl = (Znth i l_vp 0))),
  (((rp + ((i + un ) * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.undef_seg rp ((i + un ) + 1 ) (un + vn ) )
  **  (UIntArray.full rp_i un l_out )
  **  (UIntArray.full up un l_src )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "vp" ) )) # Ptr  |-> vp)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "vn" ) )) # Int  |-> vn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "rp_i" ) )) # Ptr  |-> rp_i)
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.full vp vn l_vp )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_mul_safety_wit_5 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z) (retval: Z) (l_out: (@list Z)) (val_out: Z)  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : ((list_to_Z (UINT_MOD) (l_out)) = val_out)) (PreH4 : ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : (un <= INT_MAX)) (PreH9 : ((un + vn ) <= INT_MAX)) (PreH10 : (1 <= i)) (PreH11 : (i < vn)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : (0 <= vl)) (PreH15 : (vl <= UINT_MAX)) (PreH16 : (((@Zlength Z) (l_low)) = i)) (PreH17 : (((@Zlength Z) (l_mid)) = un)) (PreH18 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH19 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH20 : (((@Zlength Z) (l_src)) = un)) (PreH21 : (((@Zlength Z) (l_vp)) = vn)) (PreH22 : (list_within_bound UINT_MOD l_done )) (PreH23 : (list_within_bound UINT_MOD l_low )) (PreH24 : (list_within_bound UINT_MOD l_mid )) (PreH25 : (list_within_bound UINT_MOD l_src )) (PreH26 : (list_within_bound UINT_MOD l_vp )) (PreH27 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH28 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH29 : (vl = (Znth i l_vp 0))),
  (((rp + ((i + un ) * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.undef_seg rp ((i + un ) + 1 ) (un + vn ) )
  **  (UIntArray.full rp_i un l_out )
  **  (UIntArray.full up un l_src )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "vp" ) )) # Ptr  |-> vp)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "vn" ) )) # Int  |-> vn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "rp_i" ) )) # Ptr  |-> rp_i)
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_mul_entail_wit_1 :=
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (((@Zlength Z) (l_src)) = un)) (PreH5 : (((@Zlength Z) (l_vp)) = vn)) (PreH6 : (list_within_bound UINT_MOD l_src )) (PreH7 : (list_within_bound UINT_MOD l_vp )),
  (UIntArray.undef_full rp (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ (0 <= (Znth 0 l_vp 0)) ”
  &&  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
  &&  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
) \/
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (((@Zlength Z) (l_src)) = un)) (PreH5 : (((@Zlength Z) (l_vp)) = vn)) (PreH6 : (list_within_bound UINT_MOD l_src )) (PreH7 : (list_within_bound UINT_MOD l_vp )),
  (UIntArray.undef_full rp (un + vn ) )
|--
  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth 0 l_vp 0)) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
).

Definition mpn_mul_entail_wit_1_split_goal_1 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (((@Zlength Z) (l_src)) = un)) (PreH5 : (((@Zlength Z) (l_vp)) = vn)) (PreH6 : (list_within_bound UINT_MOD l_src )) (PreH7 : (list_within_bound UINT_MOD l_vp )),
  (UIntArray.undef_full rp (un + vn ) )
|--
  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
.

Definition mpn_mul_entail_wit_1_split_goal_2 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (((@Zlength Z) (l_src)) = un)) (PreH5 : (((@Zlength Z) (l_vp)) = vn)) (PreH6 : (list_within_bound UINT_MOD l_src )) (PreH7 : (list_within_bound UINT_MOD l_vp )),
  (UIntArray.undef_full rp (un + vn ) )
|--
  “ (0 <= (Znth 0 l_vp 0)) ”
.

Definition mpn_mul_entail_wit_1_split_goal_3 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (((@Zlength Z) (l_src)) = un)) (PreH5 : (((@Zlength Z) (l_vp)) = vn)) (PreH6 : (list_within_bound UINT_MOD l_src )) (PreH7 : (list_within_bound UINT_MOD l_vp )),
  (UIntArray.undef_full rp (un + vn ) )
|--
  “ ((un + vn ) <= INT_MAX) ”
.

Definition mpn_mul_entail_wit_1_split_goal_spatial :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (((@Zlength Z) (l_src)) = un)) (PreH5 : (((@Zlength Z) (l_vp)) = vn)) (PreH6 : (list_within_bound UINT_MOD l_src )) (PreH7 : (list_within_bound UINT_MOD l_vp )),
  (UIntArray.undef_full rp (un + vn ) )
|--
  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
.

Definition mpn_mul_entail_wit_2 :=
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (retval: Z) (l': (@list Z)) (val': Z)  (PreH1 : (((@Zlength Z) (l')) = un)) (PreH2 : (list_within_bound UINT_MOD l' )) (PreH3 : ((list_to_Z (UINT_MOD) (l')) = val')) (PreH4 : ((val' + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_src)) * (Znth 0 l_vp 0) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : ((un + vn ) <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_src)) = un)) (PreH10 : (((@Zlength Z) (l_vp)) = vn)) (PreH11 : (list_within_bound UINT_MOD l_src )) (PreH12 : (list_within_bound UINT_MOD l_vp )) (PreH13 : (0 <= (Znth 0 l_vp 0))) (PreH14 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  (UIntArray.full rp (un + 1 ) ((@app Z) (l') (((@cons Z) (retval) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (un + 1 ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
  **  ((( &( "vl" ) )) # UInt  |-> (Znth 0 l_vp 0))
|--
  EX (l_done: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= vn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = (un + 1 )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (1) (l_vp)))) )) ”
  &&  ((( &( "vl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 (un + 1 ) l_done )
  **  (UIntArray.undef_seg rp (un + 1 ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
) \/
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z) (retval: Z) (l': (@list Z)) (val': Z)  (PreH1 : (((@Zlength Z) (l')) = un)) (PreH2 : (list_within_bound UINT_MOD l' )) (PreH3 : ((list_to_Z (UINT_MOD) (l')) = val')) (PreH4 : ((val' + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_src)) * (Znth 0 l_vp 0) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : ((un + vn ) <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_src)) = un)) (PreH10 : (((@Zlength Z) (l_vp)) = vn)) (PreH11 : (list_within_bound UINT_MOD l_src )) (PreH12 : (list_within_bound UINT_MOD l_vp )) (PreH13 : (0 <= (Znth 0 l_vp 0))) (PreH14 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  (UIntArray.full rp (un + 1 ) ((@app Z) (l') (((@cons Z) (retval) ((@nil Z))))) )
|--
  EX (l_done: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= vn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = (un + 1 )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (1) (l_vp)))) )) ”
  &&  (UIntArray.seg rp 0 (un + 1 ) l_done )
).

Definition mpn_mul_entail_wit_3 :=
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i < vn)) (PreH2 : (un > 0)) (PreH3 : (vn > 0)) (PreH4 : (vn <= un)) (PreH5 : (un <= INT_MAX)) (PreH6 : ((un + vn ) <= INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i <= vn)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= UINT_MAX)) (PreH11 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH12 : (((@Zlength Z) (l_src)) = un)) (PreH13 : (((@Zlength Z) (l_vp)) = vn)) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (list_within_bound UINT_MOD l_src )) (PreH16 : (list_within_bound UINT_MOD l_vp )) (PreH17 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  (UIntArray.seg rp 0 (un + i ) l_done )
  **  (UIntArray.undef_seg rp (un + i ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  EX (l_done_2: (@list Z))  (l_low: (@list Z))  (l_mid: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low)) = i) ”
  &&  “ (((@Zlength Z) (l_mid)) = un) ”
  &&  “ (l_done_2 = ((@app Z) (l_low) (l_mid))) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_low ) ”
  &&  “ (list_within_bound UINT_MOD l_mid ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.seg rp i (i + un ) l_mid )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
) \/
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z) (l_done: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i < vn)) (PreH2 : (un > 0)) (PreH3 : (vn > 0)) (PreH4 : (vn <= un)) (PreH5 : (un <= INT_MAX)) (PreH6 : ((un + vn ) <= INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i <= vn)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= UINT_MAX)) (PreH11 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH12 : (((@Zlength Z) (l_src)) = un)) (PreH13 : (((@Zlength Z) (l_vp)) = vn)) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (list_within_bound UINT_MOD l_src )) (PreH16 : (list_within_bound UINT_MOD l_vp )) (PreH17 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  (UIntArray.seg rp 0 (un + i ) l_done )
|--
  EX (l_low: (@list Z))  (l_mid: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low)) = i) ”
  &&  “ (((@Zlength Z) (l_mid)) = un) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_low) (l_mid)))) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_low) (l_mid)) ) ”
  &&  “ (list_within_bound UINT_MOD l_low ) ”
  &&  “ (list_within_bound UINT_MOD l_mid ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@app Z) (l_low) (l_mid)))) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.seg rp i (i + un ) l_mid )
).

Definition mpn_mul_entail_wit_4 :=
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (un <= INT_MAX)) (PreH5 : ((un + vn ) <= INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i < vn)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_low)) = i)) (PreH11 : (((@Zlength Z) (l_mid)) = un)) (PreH12 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH13 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH14 : (((@Zlength Z) (l_src)) = un)) (PreH15 : (((@Zlength Z) (l_vp)) = vn)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_low )) (PreH18 : (list_within_bound UINT_MOD l_mid )) (PreH19 : (list_within_bound UINT_MOD l_src )) (PreH20 : (list_within_bound UINT_MOD l_vp )) (PreH21 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  (UIntArray.full vp vn l_vp )
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.seg rp i (i + un ) l_mid )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full up un l_src )
|--
  EX (l_done_2: (@list Z))  (l_low_2: (@list Z))  (l_mid_2: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (0 <= (Znth i l_vp 0)) ”
  &&  “ ((Znth i l_vp 0) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low_2)) = i) ”
  &&  “ (((@Zlength Z) (l_mid_2)) = un) ”
  &&  “ (l_done_2 = ((@app Z) (l_low_2) (l_mid_2))) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_low_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_mid_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  “ ((rp + (i * sizeof(UINT))) = (rp + (i * sizeof(UINT)))) ”
  &&  “ ((Znth i l_vp 0) = (Znth i l_vp 0)) ”
  &&  (UIntArray.seg rp 0 i l_low_2 )
  **  (UIntArray.full (rp + (i * sizeof(UINT))) un l_mid_2 )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
) \/
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (un <= INT_MAX)) (PreH5 : ((un + vn ) <= INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i < vn)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_low)) = i)) (PreH11 : (((@Zlength Z) (l_mid)) = un)) (PreH12 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH13 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH14 : (((@Zlength Z) (l_src)) = un)) (PreH15 : (((@Zlength Z) (l_vp)) = vn)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_low )) (PreH18 : (list_within_bound UINT_MOD l_mid )) (PreH19 : (list_within_bound UINT_MOD l_src )) (PreH20 : (list_within_bound UINT_MOD l_vp )) (PreH21 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  (UIntArray.seg rp i (i + un ) l_mid )
|--
  EX (l_mid_2: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (0 <= (Znth i l_vp 0)) ”
  &&  “ ((Znth i l_vp 0) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low)) = i) ”
  &&  “ (((@Zlength Z) (l_mid_2)) = un) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_low) (l_mid_2)))) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_low) (l_mid_2)) ) ”
  &&  “ (list_within_bound UINT_MOD l_low ) ”
  &&  “ (list_within_bound UINT_MOD l_mid_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@app Z) (l_low) (l_mid_2)))) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  (UIntArray.full (rp + (i * sizeof(UINT))) un l_mid_2 )
).

Definition mpn_mul_entail_wit_5 :=
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z) (retval: Z) (l_out: (@list Z)) (val_out: Z)  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : ((list_to_Z (UINT_MOD) (l_out)) = val_out)) (PreH4 : ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : (un <= INT_MAX)) (PreH9 : ((un + vn ) <= INT_MAX)) (PreH10 : (1 <= i)) (PreH11 : (i < vn)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : (0 <= vl)) (PreH15 : (vl <= UINT_MAX)) (PreH16 : (((@Zlength Z) (l_low)) = i)) (PreH17 : (((@Zlength Z) (l_mid)) = un)) (PreH18 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH19 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH20 : (((@Zlength Z) (l_src)) = un)) (PreH21 : (((@Zlength Z) (l_vp)) = vn)) (PreH22 : (list_within_bound UINT_MOD l_done )) (PreH23 : (list_within_bound UINT_MOD l_low )) (PreH24 : (list_within_bound UINT_MOD l_mid )) (PreH25 : (list_within_bound UINT_MOD l_src )) (PreH26 : (list_within_bound UINT_MOD l_vp )) (PreH27 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH28 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH29 : (vl = (Znth i l_vp 0))),
  (((rp + ((i + un ) * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.undef_seg rp ((i + un ) + 1 ) (un + vn ) )
  **  (UIntArray.full rp_i un l_out )
  **  (UIntArray.full up un l_src )
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "rp_i" ) )) # Ptr  |-> rp_i)
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.full vp vn l_vp )
|--
  EX (l_done_2: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= vn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (un + (i + 1 ) )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_vp)))) )) ”
  &&  ((( &( "vl" ) )) # UInt  |->_)
  **  ((( &( "rp_i" ) )) # Ptr  |->_)
  **  (UIntArray.seg rp 0 (un + (i + 1 ) ) l_done_2 )
  **  (UIntArray.undef_seg rp (un + (i + 1 ) ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
) \/
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (un: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z) (retval: Z) (l_out: (@list Z)) (val_out: Z)  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (((@Zlength Z) (l_out)) = un)) (PreH4 : (list_within_bound UINT_MOD l_out )) (PreH5 : ((list_to_Z (UINT_MOD) (l_out)) = val_out)) (PreH6 : ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) ))) (PreH7 : (un > 0)) (PreH8 : (vn > 0)) (PreH9 : (vn <= un)) (PreH10 : (un <= INT_MAX)) (PreH11 : ((un + vn ) <= INT_MAX)) (PreH12 : (1 <= i)) (PreH13 : (i < vn)) (PreH14 : (0 <= cy)) (PreH15 : (cy <= UINT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l_low)) = i)) (PreH19 : (((@Zlength Z) (l_mid)) = un)) (PreH20 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH21 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH22 : (((@Zlength Z) (l_src)) = un)) (PreH23 : (((@Zlength Z) (l_vp)) = vn)) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : (list_within_bound UINT_MOD l_low )) (PreH26 : (list_within_bound UINT_MOD l_mid )) (PreH27 : (list_within_bound UINT_MOD l_src )) (PreH28 : (list_within_bound UINT_MOD l_vp )) (PreH29 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH30 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH31 : (vl = (Znth i l_vp 0))),
  (((rp + ((i + un ) * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.full rp_i un l_out )
  **  (UIntArray.seg rp 0 i l_low )
|--
  EX (l_done_2: (@list Z)) ,
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= vn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (un + (i + 1 ) )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_vp)))) )) ”
  &&  (UIntArray.seg rp 0 (un + (i + 1 ) ) l_done_2 )
).

Definition mpn_mul_return_wit_1 :=
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i >= vn)) (PreH2 : (un > 0)) (PreH3 : (vn > 0)) (PreH4 : (vn <= un)) (PreH5 : (un <= INT_MAX)) (PreH6 : ((un + vn ) <= INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i <= vn)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= UINT_MAX)) (PreH11 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH12 : (((@Zlength Z) (l_src)) = un)) (PreH13 : (((@Zlength Z) (l_vp)) = vn)) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (list_within_bound UINT_MOD l_src )) (PreH16 : (list_within_bound UINT_MOD l_vp )) (PreH17 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  (UIntArray.seg rp 0 (un + i ) l_done )
  **  (UIntArray.undef_seg rp (un + i ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  EX (l_out: (@list Z))  (val_out: Z) ,
  “ (((@Zlength Z) (l_out)) = (un + vn )) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_out)) = val_out) ”
  &&  “ (val_out = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (l_vp)) )) ”
  &&  (UIntArray.full rp (un + vn ) l_out )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
) \/
(
forall (l_src: (@list Z)) (l_vp: (@list Z)) (un: Z) (vn: Z) (l_done: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i >= vn)) (PreH2 : (un > 0)) (PreH3 : (vn > 0)) (PreH4 : (vn <= un)) (PreH5 : (un <= INT_MAX)) (PreH6 : ((un + vn ) <= INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i <= vn)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= UINT_MAX)) (PreH11 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH12 : (((@Zlength Z) (l_src)) = un)) (PreH13 : (((@Zlength Z) (l_vp)) = vn)) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (list_within_bound UINT_MOD l_src )) (PreH16 : (list_within_bound UINT_MOD l_vp )) (PreH17 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  TT && emp 
|--
  “ ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (l_vp)) )) ”
  &&  emp
).

Definition mpn_mul_return_wit_1_split_goal_1 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (un: Z) (vn: Z) (l_done: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i >= vn)) (PreH2 : (un > 0)) (PreH3 : (vn > 0)) (PreH4 : (vn <= un)) (PreH5 : (un <= INT_MAX)) (PreH6 : ((un + vn ) <= INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i <= vn)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= UINT_MAX)) (PreH11 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH12 : (((@Zlength Z) (l_src)) = un)) (PreH13 : (((@Zlength Z) (l_vp)) = vn)) (PreH14 : (list_within_bound UINT_MOD l_done )) (PreH15 : (list_within_bound UINT_MOD l_src )) (PreH16 : (list_within_bound UINT_MOD l_vp )) (PreH17 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (l_vp)) ))
.

Definition mpn_mul_partial_solve_wit_1 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : ((un + vn ) <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_src)) = un)) (PreH6 : (((@Zlength Z) (l_vp)) = vn)) (PreH7 : (list_within_bound UINT_MOD l_src )) (PreH8 : (list_within_bound UINT_MOD l_vp )) (PreH9 : (0 <= (Znth 0 l_vp 0))) (PreH10 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ (0 <= (Znth 0 l_vp 0)) ”
  &&  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
  &&  (((vp + (0 * sizeof(UINT)))) # UInt  |-> (Znth 0 l_vp 0))
  **  (UIntArray.missing_i vp 0 0 vn l_vp )
  **  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
  **  (UIntArray.full up un l_src )
.

Definition mpn_mul_partial_solve_wit_2 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : ((un + vn ) <= INT_MAX)) (PreH5 : (((@Zlength Z) (l_src)) = un)) (PreH6 : (((@Zlength Z) (l_vp)) = vn)) (PreH7 : (list_within_bound UINT_MOD l_src )) (PreH8 : (list_within_bound UINT_MOD l_vp )) (PreH9 : (0 <= (Znth 0 l_vp 0))) (PreH10 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  (UIntArray.full vp vn l_vp )
  **  (UIntArray.undef_full rp un )
  **  (UIntArray.undef_seg rp un (un + vn ) )
  **  (UIntArray.full up un l_src )
|--
  “ (un > 0) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ (0 <= (Znth 0 l_vp 0)) ”
  &&  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ (0 <= (Znth 0 l_vp 0)) ”
  &&  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
  &&  (UIntArray.full up un l_src )
  **  (UIntArray.undef_full rp un )
  **  (UIntArray.full vp vn l_vp )
  **  (UIntArray.undef_seg rp un (un + vn ) )
.

Definition mpn_mul_partial_solve_wit_3 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (retval: Z) (l': (@list Z)) (val': Z)  (PreH1 : (((@Zlength Z) (l')) = un)) (PreH2 : (list_within_bound UINT_MOD l' )) (PreH3 : ((list_to_Z (UINT_MOD) (l')) = val')) (PreH4 : ((val' + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_src)) * (Znth 0 l_vp 0) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : ((un + vn ) <= INT_MAX)) (PreH9 : (((@Zlength Z) (l_src)) = un)) (PreH10 : (((@Zlength Z) (l_vp)) = vn)) (PreH11 : (list_within_bound UINT_MOD l_src )) (PreH12 : (list_within_bound UINT_MOD l_vp )) (PreH13 : (0 <= (Znth 0 l_vp 0))) (PreH14 : ((Znth 0 l_vp 0) <= UINT_MAX)),
  (UIntArray.full up un l_src )
  **  (UIntArray.full rp un l' )
  **  (UIntArray.full vp vn l_vp )
  **  (UIntArray.undef_seg rp un (un + vn ) )
|--
  “ (((@Zlength Z) (l')) = un) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_src)) * (Znth 0 l_vp 0) )) ”
  &&  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ (0 <= (Znth 0 l_vp 0)) ”
  &&  “ ((Znth 0 l_vp 0) <= UINT_MAX) ”
  &&  (((rp + (un * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (un + 1 ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full rp un l' )
  **  (UIntArray.full vp vn l_vp )
.

Definition mpn_mul_partial_solve_wit_4 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (un <= INT_MAX)) (PreH5 : ((un + vn ) <= INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i < vn)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_low)) = i)) (PreH11 : (((@Zlength Z) (l_mid)) = un)) (PreH12 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH13 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH14 : (((@Zlength Z) (l_src)) = un)) (PreH15 : (((@Zlength Z) (l_vp)) = vn)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_low )) (PreH18 : (list_within_bound UINT_MOD l_mid )) (PreH19 : (list_within_bound UINT_MOD l_src )) (PreH20 : (list_within_bound UINT_MOD l_vp )) (PreH21 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))),
  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.seg rp i (i + un ) l_mid )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low)) = i) ”
  &&  “ (((@Zlength Z) (l_mid)) = un) ”
  &&  “ (l_done = ((@app Z) (l_low) (l_mid))) ”
  &&  “ (((@Zlength Z) (l_done)) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_low ) ”
  &&  “ (list_within_bound UINT_MOD l_mid ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  (((vp + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_vp 0))
  **  (UIntArray.missing_i vp i 0 vn l_vp )
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.seg rp i (i + un ) l_mid )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full up un l_src )
.

Definition mpn_mul_partial_solve_wit_5 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z)  (PreH1 : (un > 0)) (PreH2 : (vn > 0)) (PreH3 : (vn <= un)) (PreH4 : (un <= INT_MAX)) (PreH5 : ((un + vn ) <= INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i < vn)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : (0 <= vl)) (PreH11 : (vl <= UINT_MAX)) (PreH12 : (((@Zlength Z) (l_low)) = i)) (PreH13 : (((@Zlength Z) (l_mid)) = un)) (PreH14 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH15 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH16 : (((@Zlength Z) (l_src)) = un)) (PreH17 : (((@Zlength Z) (l_vp)) = vn)) (PreH18 : (list_within_bound UINT_MOD l_done )) (PreH19 : (list_within_bound UINT_MOD l_low )) (PreH20 : (list_within_bound UINT_MOD l_mid )) (PreH21 : (list_within_bound UINT_MOD l_src )) (PreH22 : (list_within_bound UINT_MOD l_vp )) (PreH23 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH24 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH25 : (vl = (Znth i l_vp 0))),
  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.full rp_i un l_mid )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (un > 0) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_mid)) = un) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_mid ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low)) = i) ”
  &&  “ (((@Zlength Z) (l_mid)) = un) ”
  &&  “ (l_done = ((@app Z) (l_low) (l_mid))) ”
  &&  “ (((@Zlength Z) (l_done)) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_low ) ”
  &&  “ (list_within_bound UINT_MOD l_mid ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  “ (rp_i = (rp + (i * sizeof(UINT)))) ”
  &&  “ (vl = (Znth i l_vp 0)) ”
  &&  (UIntArray.full rp_i un l_mid )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full vp vn l_vp )
.

Definition mpn_mul_partial_solve_wit_6 :=
forall (l_src: (@list Z)) (l_vp: (@list Z)) (rp: Z) (up: Z) (un: Z) (vp: Z) (vn: Z) (l_done: (@list Z)) (l_low: (@list Z)) (l_mid: (@list Z)) (i: Z) (cy: Z) (vl: Z) (rp_i: Z) (retval: Z) (l_out: (@list Z)) (val_out: Z)  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : ((list_to_Z (UINT_MOD) (l_out)) = val_out)) (PreH4 : ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) ))) (PreH5 : (un > 0)) (PreH6 : (vn > 0)) (PreH7 : (vn <= un)) (PreH8 : (un <= INT_MAX)) (PreH9 : ((un + vn ) <= INT_MAX)) (PreH10 : (1 <= i)) (PreH11 : (i < vn)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : (0 <= vl)) (PreH15 : (vl <= UINT_MAX)) (PreH16 : (((@Zlength Z) (l_low)) = i)) (PreH17 : (((@Zlength Z) (l_mid)) = un)) (PreH18 : (l_done = ((@app Z) (l_low) (l_mid)))) (PreH19 : (((@Zlength Z) (l_done)) = (un + i ))) (PreH20 : (((@Zlength Z) (l_src)) = un)) (PreH21 : (((@Zlength Z) (l_vp)) = vn)) (PreH22 : (list_within_bound UINT_MOD l_done )) (PreH23 : (list_within_bound UINT_MOD l_low )) (PreH24 : (list_within_bound UINT_MOD l_mid )) (PreH25 : (list_within_bound UINT_MOD l_src )) (PreH26 : (list_within_bound UINT_MOD l_vp )) (PreH27 : ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) ))) (PreH28 : (rp_i = (rp + (i * sizeof(UINT))))) (PreH29 : (vl = (Znth i l_vp 0))),
  (UIntArray.full rp_i un l_out )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.undef_seg rp (i + un ) (un + vn ) )
  **  (UIntArray.full vp vn l_vp )
|--
  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_out)) = val_out) ”
  &&  “ ((val_out + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l_mid)) + ((list_to_Z (UINT_MOD) (l_src)) * vl ) )) ”
  &&  “ (un > 0) ”
  &&  “ (vn > 0) ”
  &&  “ (vn <= un) ”
  &&  “ (un <= INT_MAX) ”
  &&  “ ((un + vn ) <= INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i < vn) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_low)) = i) ”
  &&  “ (((@Zlength Z) (l_mid)) = un) ”
  &&  “ (l_done = ((@app Z) (l_low) (l_mid))) ”
  &&  “ (((@Zlength Z) (l_done)) = (un + i )) ”
  &&  “ (((@Zlength Z) (l_src)) = un) ”
  &&  “ (((@Zlength Z) (l_vp)) = vn) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_low ) ”
  &&  “ (list_within_bound UINT_MOD l_mid ) ”
  &&  “ (list_within_bound UINT_MOD l_src ) ”
  &&  “ (list_within_bound UINT_MOD l_vp ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = ((list_to_Z (UINT_MOD) (l_src)) * (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_vp)))) )) ”
  &&  “ (rp_i = (rp + (i * sizeof(UINT)))) ”
  &&  “ (vl = (Znth i l_vp 0)) ”
  &&  (((rp + ((i + un ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp ((i + un ) + 1 ) (un + vn ) )
  **  (UIntArray.full rp_i un l_out )
  **  (UIntArray.full up un l_src )
  **  (UIntArray.seg rp 0 i l_low )
  **  (UIntArray.full vp vn l_vp )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_mul_safety_wit_1 : mpn_mul_safety_wit_1.
Axiom proof_of_mpn_mul_safety_wit_2 : mpn_mul_safety_wit_2.
Axiom proof_of_mpn_mul_safety_wit_3 : mpn_mul_safety_wit_3.
Axiom proof_of_mpn_mul_safety_wit_4 : mpn_mul_safety_wit_4.
Axiom proof_of_mpn_mul_safety_wit_5 : mpn_mul_safety_wit_5.
Axiom proof_of_mpn_mul_entail_wit_1 : mpn_mul_entail_wit_1.
Axiom proof_of_mpn_mul_entail_wit_2 : mpn_mul_entail_wit_2.
Axiom proof_of_mpn_mul_entail_wit_3 : mpn_mul_entail_wit_3.
Axiom proof_of_mpn_mul_entail_wit_4 : mpn_mul_entail_wit_4.
Axiom proof_of_mpn_mul_entail_wit_5 : mpn_mul_entail_wit_5.
Axiom proof_of_mpn_mul_return_wit_1 : mpn_mul_return_wit_1.
Axiom proof_of_mpn_mul_partial_solve_wit_1 : mpn_mul_partial_solve_wit_1.
Axiom proof_of_mpn_mul_partial_solve_wit_2 : mpn_mul_partial_solve_wit_2.
Axiom proof_of_mpn_mul_partial_solve_wit_3 : mpn_mul_partial_solve_wit_3.
Axiom proof_of_mpn_mul_partial_solve_wit_4 : mpn_mul_partial_solve_wit_4.
Axiom proof_of_mpn_mul_partial_solve_wit_5 : mpn_mul_partial_solve_wit_5.
Axiom proof_of_mpn_mul_partial_solve_wit_6 : mpn_mul_partial_solve_wit_6.

End VC_Correct.
