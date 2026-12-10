From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_add_n.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )))
  F.
Definition rp_eq_bp : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )))
  F.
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
End mpn_add_n.
End Specs.

Module FnPtrSpec.
Module mpn_add_n.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_add_n" ) ) Specs.mpn_add_n.non_alias.
Definition rp_eq_bp : Assertion :=
  func_ptr_spec ( &( "mpn_add_n" ) ) Specs.mpn_add_n.rp_eq_bp.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_add_n" ) ) Specs.mpn_add_n.rp_eq_ap.
End mpn_add_n.
End FnPtrSpec.

(*----- Function mpn_add_n -----*)

Definition mpn_add_n_safety_wit_1_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (rp = bp)) (PreH8 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_2_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (rp = ap)) (PreH8 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_3_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_4_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (rp = bp)) (PreH8 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_5_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (rp = ap)) (PreH8 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_6_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_7_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_8_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_9_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_10_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_11_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_12_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_13_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_14_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_15_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_16_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_17_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_18_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_19_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_20_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_21_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_22_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_23_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_24_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_25_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_26_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_27_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_28_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_29_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_30_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_entail_wit_1_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (rp = rp)) (PreH2 : (n >= 0)) (PreH3 : (((@Zlength Z) (l_a)) = n)) (PreH4 : (((@Zlength Z) (l_b)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH6 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH7 : (list_within_bound UINT_MOD l_a )) (PreH8 : (list_within_bound UINT_MOD l_b )) (PreH9 : (rp = bp)) (PreH10 : (n >= 0)),
  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r: (@list Z))  (val_a_prefix: Z)  (val_b_prefix: Z)  (val_r: Z) ,
  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (0 * (Z.pow (UINT_MOD) (0)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg rp 0 0 l_r )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = bp)) (PreH9 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = bp)) (PreH9 : (n >= 0)),
  (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = bp)) (PreH9 : (n >= 0)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = bp)) (PreH9 : (n >= 0)),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_add_n_entail_wit_2_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (rp = rp)) (PreH2 : (n >= 0)) (PreH3 : (((@Zlength Z) (l_a)) = n)) (PreH4 : (((@Zlength Z) (l_b)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH6 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH7 : (list_within_bound UINT_MOD l_a )) (PreH8 : (list_within_bound UINT_MOD l_b )) (PreH9 : (rp = ap)) (PreH10 : (n >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
|--
  EX (l_r: (@list Z))  (val_a_prefix: Z)  (val_b_prefix: Z)  (val_r: Z) ,
  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (0 * (Z.pow (UINT_MOD) (0)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 0 l_r )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = ap)) (PreH9 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = ap)) (PreH9 : (n >= 0)),
  (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = ap)) (PreH9 : (n >= 0)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = ap)) (PreH9 : (n >= 0)),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_add_n_entail_wit_3_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.undef_full rp n )
|--
  EX (l_r: (@list Z))  (val_a_prefix: Z)  (val_b_prefix: Z)  (val_r: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = 0) ”
  &&  “ ((val_r + (0 * (Z.pow (UINT_MOD) (0)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp 0 l_r )
  **  (UIntArray.undef_seg rp 0 n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_3_non_alias_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_3_non_alias_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition mpn_add_n_entail_wit_3_non_alias_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_add_n_entail_wit_4_1_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = bp) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
).

Definition mpn_add_n_entail_wit_4_2_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = bp) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
).

Definition mpn_add_n_entail_wit_4_3_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = bp) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
).

Definition mpn_add_n_entail_wit_4_4_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = bp) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_b)) )
).

Definition mpn_add_n_entail_wit_5_1_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = ap) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
).

Definition mpn_add_n_entail_wit_5_2_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = ap) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
).

Definition mpn_add_n_entail_wit_5_3_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = ap) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
).

Definition mpn_add_n_entail_wit_5_4_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r_2 + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)))) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  EX (l_r_2: (@list Z)) ,
  “ (rp = ap) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= 2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_r_2)) + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_r_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l_a)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l_a))) (l_a)) )
).

Definition mpn_add_n_entail_wit_6_1_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_6_1_non_alias_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_6_1_non_alias_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_6_1_non_alias_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_entail_wit_6_2_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_6_2_non_alias_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_6_2_non_alias_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_6_2_non_alias_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_entail_wit_6_3_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_6_3_non_alias_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_6_3_non_alias_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_6_3_non_alias_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_entail_wit_6_4_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_6_4_non_alias_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_6_4_non_alias_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_6_4_non_alias_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_return_wit_1_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (rp = bp)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = bp)) (PreH26 : (n >= 0)),
  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (rp = bp)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = bp)) (PreH26 : (n >= 0)),
  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )
).

Definition mpn_add_n_return_wit_2_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (rp = ap)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = ap)) (PreH26 : (n >= 0)),
  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (rp = ap)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = ap)) (PreH26 : (n >= 0)),
  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
).

Definition mpn_add_n_return_wit_3_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (list_within_bound UINT_MOD l_a )) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (list_within_bound UINT_MOD l_a )) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full rp i l_r )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )
).

Definition mpn_add_n_partial_solve_wit_1_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (n >= 0)),
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )
|--
  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_add_n_partial_solve_wit_2_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (rp = ap)) (PreH2 : (n >= 0)),
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
.

Definition mpn_add_n_partial_solve_wit_3_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (rp = bp)) (PreH2 : (n >= 0)),
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
.

Definition mpn_add_n_partial_solve_wit_4_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (rp = ap)) (PreH8 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
.

Definition mpn_add_n_partial_solve_wit_5_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH5 : (list_within_bound UINT_MOD l_a )) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (rp = bp)) (PreH8 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
.

Definition mpn_add_n_partial_solve_wit_6_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = ap)) (PreH9 : (n >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg ap 0 0 (@nil Z) )
  **  (UIntArray.seg ap 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
|--
  “ (rp = rp) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
.

Definition mpn_add_n_partial_solve_wit_7_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)) (PreH3 : (((@Zlength Z) (l_b)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_a )) (PreH7 : (list_within_bound UINT_MOD l_b )) (PreH8 : (rp = bp)) (PreH9 : (n >= 0)),
  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg bp 0 0 (@nil Z) )
  **  (UIntArray.seg bp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
|--
  “ (rp = rp) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
.

Definition mpn_add_n_partial_solve_wit_8_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (rp = ap)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = ap)) (PreH26 : (n >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
|--
  “ (rp = rp) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.full bp n l_b )
.

Definition mpn_add_n_partial_solve_wit_9_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (rp = bp)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = bp)) (PreH26 : (n >= 0)),
  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
|--
  “ (rp = rp) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  ((( &( "bp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.full ap n l_a )
.

Definition mpn_add_n_partial_solve_wit_10_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : (i < n)) (PreH3 : (rp = bp)) (PreH4 : (n >= 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= cy)) (PreH8 : (cy <= 2)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH12 : (list_within_bound UINT_MOD l_r )) (PreH13 : (list_within_bound UINT_MOD l_a )) (PreH14 : (list_within_bound UINT_MOD l_b )) (PreH15 : (((@Zlength Z) (l_r)) = i)) (PreH16 : (((@Zlength Z) (l_a)) = n)) (PreH17 : (((@Zlength Z) (l_b)) = n)) (PreH18 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH19 : (n >= 0)) (PreH20 : (((@Zlength Z) (l_a)) = n)) (PreH21 : (((@Zlength Z) (l_b)) = n)) (PreH22 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH23 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH24 : (list_within_bound UINT_MOD l_a )) (PreH25 : (list_within_bound UINT_MOD l_b )) (PreH26 : (rp = bp)) (PreH27 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.full ap n l_a )
|--
  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_a 0))
  **  (UIntArray.missing_i ap i 0 n l_a )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_11_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : (i < n)) (PreH3 : (rp = ap)) (PreH4 : (n >= 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= cy)) (PreH8 : (cy <= 2)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH12 : (list_within_bound UINT_MOD l_r )) (PreH13 : (list_within_bound UINT_MOD l_a )) (PreH14 : (list_within_bound UINT_MOD l_b )) (PreH15 : (((@Zlength Z) (l_r)) = i)) (PreH16 : (((@Zlength Z) (l_a)) = n)) (PreH17 : (((@Zlength Z) (l_b)) = n)) (PreH18 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH19 : (n >= 0)) (PreH20 : (((@Zlength Z) (l_a)) = n)) (PreH21 : (((@Zlength Z) (l_b)) = n)) (PreH22 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH23 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH24 : (list_within_bound UINT_MOD l_a )) (PreH25 : (list_within_bound UINT_MOD l_b )) (PreH26 : (rp = ap)) (PreH27 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.full bp n l_b )
|--
  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0))
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.full bp n l_b )
.

Definition mpn_add_n_partial_solve_wit_12_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (list_within_bound UINT_MOD l_a )) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_a 0))
  **  (UIntArray.missing_i ap i 0 n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full bp n l_b )
.

Definition mpn_add_n_partial_solve_wit_13_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (rp = bp)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = bp)) (PreH26 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_14_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (rp = ap)) (PreH3 : (n >= 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (list_within_bound UINT_MOD l_a )) (PreH13 : (list_within_bound UINT_MOD l_b )) (PreH14 : (((@Zlength Z) (l_r)) = i)) (PreH15 : (((@Zlength Z) (l_a)) = n)) (PreH16 : (((@Zlength Z) (l_b)) = n)) (PreH17 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH18 : (n >= 0)) (PreH19 : (((@Zlength Z) (l_a)) = n)) (PreH20 : (((@Zlength Z) (l_b)) = n)) (PreH21 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH22 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH23 : (list_within_bound UINT_MOD l_a )) (PreH24 : (list_within_bound UINT_MOD l_b )) (PreH25 : (rp = ap)) (PreH26 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
  **  (UIntArray.full bp n l_b )
|--
  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (((bp + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_b 0))
  **  (UIntArray.missing_i bp i 0 n l_b )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_15_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (list_within_bound UINT_MOD l_a )) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full bp n l_b )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((bp + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_b 0))
  **  (UIntArray.missing_i bp i 0 n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_add_n_partial_solve_wit_16_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_17_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_18_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_19_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = ap)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = ap)) (PreH28 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_20_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_21_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_22_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_23_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (rp = bp)) (PreH5 : (n >= 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= 2)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : (list_within_bound UINT_MOD l_a )) (PreH15 : (list_within_bound UINT_MOD l_b )) (PreH16 : (((@Zlength Z) (l_r)) = i)) (PreH17 : (((@Zlength Z) (l_a)) = n)) (PreH18 : (((@Zlength Z) (l_b)) = n)) (PreH19 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH20 : (n >= 0)) (PreH21 : (((@Zlength Z) (l_a)) = n)) (PreH22 : (((@Zlength Z) (l_b)) = n)) (PreH23 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH24 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH25 : (list_within_bound UINT_MOD l_a )) (PreH26 : (list_within_bound UINT_MOD l_b )) (PreH27 : (rp = bp)) (PreH28 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ (rp = rp) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_24_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH3 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH4 : (i < n)) (PreH5 : (rp = bp)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = bp)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_25_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH3 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH4 : (i < n)) (PreH5 : (rp = bp)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = bp)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_26_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH3 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH4 : (i < n)) (PreH5 : (rp = bp)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = bp)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) >= (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_27_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0))) (PreH3 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH4 : (i < n)) (PreH5 : (rp = bp)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = bp)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0) )) (32)) < (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_28_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH3 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH4 : (i < n)) (PreH5 : (rp = ap)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = ap)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_29_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH3 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy)) (PreH4 : (i < n)) (PreH5 : (rp = ap)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = ap)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_30_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH3 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH4 : (i < n)) (PreH5 : (rp = ap)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = ap)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_31_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (rp = rp)) (PreH2 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH3 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy)) (PreH4 : (i < n)) (PreH5 : (rp = ap)) (PreH6 : (n >= 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= 2)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH13 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH14 : (list_within_bound UINT_MOD l_r )) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : (list_within_bound UINT_MOD l_b )) (PreH17 : (((@Zlength Z) (l_r)) = i)) (PreH18 : (((@Zlength Z) (l_a)) = n)) (PreH19 : (((@Zlength Z) (l_b)) = n)) (PreH20 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH21 : (n >= 0)) (PreH22 : (((@Zlength Z) (l_a)) = n)) (PreH23 : (((@Zlength Z) (l_b)) = n)) (PreH24 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH25 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH26 : (list_within_bound UINT_MOD l_a )) (PreH27 : (list_within_bound UINT_MOD l_b )) (PreH28 : (rp = ap)) (PreH29 : (n >= 0)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i l_r )
.

Definition mpn_add_n_partial_solve_wit_32_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_partial_solve_wit_33_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_partial_solve_wit_34_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_partial_solve_wit_35_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH18 : (list_within_bound UINT_MOD l_a )) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_which_implies_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
).

Definition mpn_add_n_which_implies_wit_2 :=
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
).

Definition mpn_add_n_which_implies_wit_3 :=
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
).

Definition mpn_add_n_which_implies_wit_4 :=
(
forall (l_a: (@list Z)) (n: Z) (ap: Z)  (PreH1 : (n >= 0)),
  (UIntArray.full ap n l_a )
|--
  “ (n >= 0) ”
  &&  (UIntArray.seg ap 0 0 (@nil Z) )
  **  (UIntArray.seg ap 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
) \/
(
forall (l_a: (@list Z)) (n: Z) (ap: Z)  (PreH1 : (n >= 0)),
  (UIntArray.full ap n l_a )
|--
  (UIntArray.seg ap 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
).

Definition mpn_add_n_which_implies_wit_4_split_goal_spatial :=
forall (l_a: (@list Z)) (n: Z) (ap: Z)  (PreH1 : (n >= 0)),
  (UIntArray.full ap n l_a )
|--
  (UIntArray.seg ap 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
.

Definition mpn_add_n_which_implies_wit_5 :=
(
forall (l_a: (@list Z)) (l_b: (@list Z)) (n: Z) (bp: Z)  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)),
  (UIntArray.full bp n l_b )
|--
  “ (n >= 0) ”
  &&  (UIntArray.seg bp 0 0 (@nil Z) )
  **  (UIntArray.seg bp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
) \/
(
forall (l_a: (@list Z)) (l_b: (@list Z)) (n: Z) (bp: Z)  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)),
  (UIntArray.full bp n l_b )
|--
  (UIntArray.seg bp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
).

Definition mpn_add_n_which_implies_wit_5_split_goal_spatial :=
forall (l_a: (@list Z)) (l_b: (@list Z)) (n: Z) (bp: Z)  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l_a)) = n)),
  (UIntArray.full bp n l_b )
|--
  (UIntArray.seg bp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
.

Definition mpn_add_n_which_implies_wit_6 :=
forall (l_a: (@list Z)) (rp: Z) (ap: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg ap 0 0 (@nil Z) )
  **  (UIntArray.seg ap 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_a)) )
.

Definition mpn_add_n_which_implies_wit_7 :=
forall (l_a: (@list Z)) (l_b: (@list Z)) (rp: Z) (bp: Z)  (PreH1 : (rp = bp)),
  (UIntArray.seg bp 0 0 (@nil Z) )
  **  (UIntArray.seg bp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
|--
  “ (rp = bp) ”
  &&  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l_a)) ((@sublist Z) (0) (((@Zlength Z) (l_a))) (l_b)) )
.

Definition mpn_add_n_which_implies_wit_8 :=
forall (l_a: (@list Z)) (rp: Z) (ap: Z) (i: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
.

Definition mpn_add_n_which_implies_wit_9 :=
forall (l_a: (@list Z)) (l_b: (@list Z)) (rp: Z) (bp: Z) (i: Z)  (PreH1 : (rp = bp)),
  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
|--
  “ (rp = bp) ”
  &&  (UIntArray.seg bp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
.

Definition mpn_add_n_which_implies_wit_10 :=
forall (l_a: (@list Z)) (rp: Z) (ap: Z) (i: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg ap i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_a)) )
.

Definition mpn_add_n_which_implies_wit_11 :=
forall (l_a: (@list Z)) (l_b: (@list Z)) (rp: Z) (bp: Z) (i: Z)  (PreH1 : (rp = bp)),
  (UIntArray.seg bp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
|--
  “ (rp = bp) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l_a)) ((@sublist Z) (i) (((@Zlength Z) (l_a))) (l_b)) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_add_n_safety_wit_1_rp_eq_bp : mpn_add_n_safety_wit_1_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_2_rp_eq_ap : mpn_add_n_safety_wit_2_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_3_non_alias : mpn_add_n_safety_wit_3_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_4_rp_eq_bp : mpn_add_n_safety_wit_4_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_5_rp_eq_ap : mpn_add_n_safety_wit_5_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_6_non_alias : mpn_add_n_safety_wit_6_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_7_rp_eq_bp : mpn_add_n_safety_wit_7_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_8_rp_eq_bp : mpn_add_n_safety_wit_8_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_9_rp_eq_bp : mpn_add_n_safety_wit_9_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_10_rp_eq_bp : mpn_add_n_safety_wit_10_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_11_rp_eq_bp : mpn_add_n_safety_wit_11_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_12_rp_eq_bp : mpn_add_n_safety_wit_12_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_13_rp_eq_bp : mpn_add_n_safety_wit_13_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_14_rp_eq_bp : mpn_add_n_safety_wit_14_rp_eq_bp.
Axiom proof_of_mpn_add_n_safety_wit_15_rp_eq_ap : mpn_add_n_safety_wit_15_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_16_rp_eq_ap : mpn_add_n_safety_wit_16_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_17_rp_eq_ap : mpn_add_n_safety_wit_17_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_18_rp_eq_ap : mpn_add_n_safety_wit_18_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_19_rp_eq_ap : mpn_add_n_safety_wit_19_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_20_rp_eq_ap : mpn_add_n_safety_wit_20_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_21_rp_eq_ap : mpn_add_n_safety_wit_21_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_22_rp_eq_ap : mpn_add_n_safety_wit_22_rp_eq_ap.
Axiom proof_of_mpn_add_n_safety_wit_23_non_alias : mpn_add_n_safety_wit_23_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_24_non_alias : mpn_add_n_safety_wit_24_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_25_non_alias : mpn_add_n_safety_wit_25_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_26_non_alias : mpn_add_n_safety_wit_26_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_27_non_alias : mpn_add_n_safety_wit_27_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_28_non_alias : mpn_add_n_safety_wit_28_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_29_non_alias : mpn_add_n_safety_wit_29_non_alias.
Axiom proof_of_mpn_add_n_safety_wit_30_non_alias : mpn_add_n_safety_wit_30_non_alias.
Axiom proof_of_mpn_add_n_entail_wit_1_rp_eq_bp : mpn_add_n_entail_wit_1_rp_eq_bp.
Axiom proof_of_mpn_add_n_entail_wit_2_rp_eq_ap : mpn_add_n_entail_wit_2_rp_eq_ap.
Axiom proof_of_mpn_add_n_entail_wit_3_non_alias : mpn_add_n_entail_wit_3_non_alias.
Axiom proof_of_mpn_add_n_entail_wit_4_1_rp_eq_bp : mpn_add_n_entail_wit_4_1_rp_eq_bp.
Axiom proof_of_mpn_add_n_entail_wit_4_2_rp_eq_bp : mpn_add_n_entail_wit_4_2_rp_eq_bp.
Axiom proof_of_mpn_add_n_entail_wit_4_3_rp_eq_bp : mpn_add_n_entail_wit_4_3_rp_eq_bp.
Axiom proof_of_mpn_add_n_entail_wit_4_4_rp_eq_bp : mpn_add_n_entail_wit_4_4_rp_eq_bp.
Axiom proof_of_mpn_add_n_entail_wit_5_1_rp_eq_ap : mpn_add_n_entail_wit_5_1_rp_eq_ap.
Axiom proof_of_mpn_add_n_entail_wit_5_2_rp_eq_ap : mpn_add_n_entail_wit_5_2_rp_eq_ap.
Axiom proof_of_mpn_add_n_entail_wit_5_3_rp_eq_ap : mpn_add_n_entail_wit_5_3_rp_eq_ap.
Axiom proof_of_mpn_add_n_entail_wit_5_4_rp_eq_ap : mpn_add_n_entail_wit_5_4_rp_eq_ap.
Axiom proof_of_mpn_add_n_entail_wit_6_1_non_alias : mpn_add_n_entail_wit_6_1_non_alias.
Axiom proof_of_mpn_add_n_entail_wit_6_2_non_alias : mpn_add_n_entail_wit_6_2_non_alias.
Axiom proof_of_mpn_add_n_entail_wit_6_3_non_alias : mpn_add_n_entail_wit_6_3_non_alias.
Axiom proof_of_mpn_add_n_entail_wit_6_4_non_alias : mpn_add_n_entail_wit_6_4_non_alias.
Axiom proof_of_mpn_add_n_return_wit_1_rp_eq_bp : mpn_add_n_return_wit_1_rp_eq_bp.
Axiom proof_of_mpn_add_n_return_wit_2_rp_eq_ap : mpn_add_n_return_wit_2_rp_eq_ap.
Axiom proof_of_mpn_add_n_return_wit_3_non_alias : mpn_add_n_return_wit_3_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_1_non_alias : mpn_add_n_partial_solve_wit_1_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_2_rp_eq_ap : mpn_add_n_partial_solve_wit_2_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_3_rp_eq_bp : mpn_add_n_partial_solve_wit_3_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_4_rp_eq_ap : mpn_add_n_partial_solve_wit_4_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_5_rp_eq_bp : mpn_add_n_partial_solve_wit_5_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_6_rp_eq_ap : mpn_add_n_partial_solve_wit_6_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_7_rp_eq_bp : mpn_add_n_partial_solve_wit_7_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_8_rp_eq_ap : mpn_add_n_partial_solve_wit_8_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_9_rp_eq_bp : mpn_add_n_partial_solve_wit_9_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_10_rp_eq_bp : mpn_add_n_partial_solve_wit_10_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_11_rp_eq_ap : mpn_add_n_partial_solve_wit_11_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_12_non_alias : mpn_add_n_partial_solve_wit_12_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_13_rp_eq_bp : mpn_add_n_partial_solve_wit_13_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_14_rp_eq_ap : mpn_add_n_partial_solve_wit_14_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_15_non_alias : mpn_add_n_partial_solve_wit_15_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_16_rp_eq_ap : mpn_add_n_partial_solve_wit_16_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_17_rp_eq_ap : mpn_add_n_partial_solve_wit_17_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_18_rp_eq_ap : mpn_add_n_partial_solve_wit_18_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_19_rp_eq_ap : mpn_add_n_partial_solve_wit_19_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_20_rp_eq_bp : mpn_add_n_partial_solve_wit_20_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_21_rp_eq_bp : mpn_add_n_partial_solve_wit_21_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_22_rp_eq_bp : mpn_add_n_partial_solve_wit_22_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_23_rp_eq_bp : mpn_add_n_partial_solve_wit_23_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_24_rp_eq_bp : mpn_add_n_partial_solve_wit_24_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_25_rp_eq_bp : mpn_add_n_partial_solve_wit_25_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_26_rp_eq_bp : mpn_add_n_partial_solve_wit_26_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_27_rp_eq_bp : mpn_add_n_partial_solve_wit_27_rp_eq_bp.
Axiom proof_of_mpn_add_n_partial_solve_wit_28_rp_eq_ap : mpn_add_n_partial_solve_wit_28_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_29_rp_eq_ap : mpn_add_n_partial_solve_wit_29_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_30_rp_eq_ap : mpn_add_n_partial_solve_wit_30_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_31_rp_eq_ap : mpn_add_n_partial_solve_wit_31_rp_eq_ap.
Axiom proof_of_mpn_add_n_partial_solve_wit_32_non_alias : mpn_add_n_partial_solve_wit_32_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_33_non_alias : mpn_add_n_partial_solve_wit_33_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_34_non_alias : mpn_add_n_partial_solve_wit_34_non_alias.
Axiom proof_of_mpn_add_n_partial_solve_wit_35_non_alias : mpn_add_n_partial_solve_wit_35_non_alias.
Axiom proof_of_mpn_add_n_which_implies_wit_1 : mpn_add_n_which_implies_wit_1.
Axiom proof_of_mpn_add_n_which_implies_wit_2 : mpn_add_n_which_implies_wit_2.
Axiom proof_of_mpn_add_n_which_implies_wit_3 : mpn_add_n_which_implies_wit_3.
Axiom proof_of_mpn_add_n_which_implies_wit_4 : mpn_add_n_which_implies_wit_4.
Axiom proof_of_mpn_add_n_which_implies_wit_5 : mpn_add_n_which_implies_wit_5.
Axiom proof_of_mpn_add_n_which_implies_wit_6 : mpn_add_n_which_implies_wit_6.
Axiom proof_of_mpn_add_n_which_implies_wit_7 : mpn_add_n_which_implies_wit_7.
Axiom proof_of_mpn_add_n_which_implies_wit_8 : mpn_add_n_which_implies_wit_8.
Axiom proof_of_mpn_add_n_which_implies_wit_9 : mpn_add_n_which_implies_wit_9.
Axiom proof_of_mpn_add_n_which_implies_wit_10 : mpn_add_n_which_implies_wit_10.
Axiom proof_of_mpn_add_n_which_implies_wit_11 : mpn_add_n_which_implies_wit_11.

End VC_Correct.
