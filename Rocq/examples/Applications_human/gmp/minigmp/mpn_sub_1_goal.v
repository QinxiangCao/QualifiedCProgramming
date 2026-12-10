From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_sub_1.
Definition basic : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )))
  F.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
End mpn_sub_1.
End Specs.

Module FnPtrSpec.
Module mpn_sub_1.
Definition basic : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.basic.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.rp_eq_ap.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.non_alias.
End mpn_sub_1.
End FnPtrSpec.

(*----- Function mpn_sub_1 -----*)

Definition mpn_sub_1_safety_wit_1_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (rp = ap)) (PreH5 : (n > 0)) (PreH6 : (b = b0)) (PreH7 : (0 <= b0)) (PreH8 : (b0 <= UINT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_sub_1_safety_wit_2_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (rp <> ap)) (PreH5 : (n > 0)) (PreH6 : (b = b0)) (PreH7 : (0 <= b0)) (PreH8 : (b0 <= UINT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> b)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_sub_1_safety_wit_3_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_4_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_5_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_6_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_7_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) >= b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg rp (0 + 1 ) n )
  **  (((rp + (i * sizeof(UINT)))) # UInt  |-> ((Znth i l 0) - b0 ))
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_8_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) >= b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg rp (0 + 1 ) n )
  **  (((rp + (i * sizeof(UINT)))) # UInt  |-> ((Znth i l 0) - b0 ))
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_9_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) < b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg rp (0 + 1 ) n )
  **  (((rp + (i * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) - b0 )) (32)))
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_10_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) < b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg rp (0 + 1 ) n )
  **  (((rp + (i * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) - b0 )) (32)))
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_11_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  (UIntArray.seg rp 0 i l' )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_12_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_13_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  (UIntArray.seg rp 0 i l' )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_14_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  ((( &( "a" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_15_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_16_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_17_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_18_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_entail_wit_1_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (rp = rp)) (PreH2 : (n >= 0)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (rp = ap)) (PreH7 : (n > 0)) (PreH8 : (b = b0)) (PreH9 : (0 <= b0)) (PreH10 : (b0 <= UINT_MAX)),
  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
  **  ((( &( "b" ) )) # UInt  |-> b)
|--
  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (0 = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "b" ) )) # UInt  |-> b0)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_entail_wit_2_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (rp <> ap)) (PreH5 : (n > 0)) (PreH6 : (b = b0)) (PreH7 : (0 <= b0)) (PreH8 : (b0 <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  ((( &( "b" ) )) # UInt  |-> b)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (0 = 0) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "b" ) )) # UInt  |-> b0)
  **  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_sub_1_entail_wit_3_1_rp_eq_ap :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 i l' )
|--
  EX (l'_2: (@list Z))  (val1_2: Z)  (val2_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l'_2)) = val2_2) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2_2 - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1_2 - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l'_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 i l' )
|--
  EX (l'_2: (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (l'_2)) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l'_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
).

Definition mpn_sub_1_entail_wit_3_2_rp_eq_ap :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 i l' )
|--
  EX (l'_2: (@list Z))  (val1_2: Z)  (val2_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l'_2)) = val2_2) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2_2 - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1_2 - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l'_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 i l' )
|--
  EX (l'_2: (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (l'_2)) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l'_2 )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
).

Definition mpn_sub_1_entail_wit_4_1_non_alias :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
|--
  EX (l'_2: (@list Z))  (val1_2: Z)  (val2_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l'_2)) = val2_2) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2_2 - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1_2 - b0 )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l'_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))))) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_1_entail_wit_4_1_non_alias_split_goal_1 :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))))) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 ))
.

Definition mpn_sub_1_entail_wit_4_1_non_alias_split_goal_2 :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))) )
.

Definition mpn_sub_1_entail_wit_4_1_non_alias_split_goal_3 :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (((@Zlength Z) (((@app Z) (l') (((@cons Z) (((Znth i l 0) - b )) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_1_entail_wit_4_2_non_alias :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
|--
  EX (l'_2: (@list Z))  (val1_2: Z)  (val2_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l'_2)) = val2_2) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2_2 - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1_2 - b0 )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l'_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))))) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_1_entail_wit_4_2_non_alias_split_goal_1 :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))))) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 ))
.

Definition mpn_sub_1_entail_wit_4_2_non_alias_split_goal_2 :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))) )
.

Definition mpn_sub_1_entail_wit_4_2_non_alias_split_goal_3 :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (((@Zlength Z) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_1_entail_wit_5_1_rp_eq_ap :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  EX (l': (@list Z))  (val1: Z)  (val2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l' )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  EX (l': (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (l')) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l' )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
).

Definition mpn_sub_1_entail_wit_5_2_rp_eq_ap :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  EX (l': (@list Z))  (val1: Z)  (val2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l' )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) - b0 )) (32))) (((@sublist Z) (i) (((@Zlength Z) (l))) (l)))) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  EX (l': (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (l')) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l' )
  **  (UIntArray.seg rp (i + 1 ) ((@Zlength Z) (l)) ((@sublist Z) ((i + 1 )) (((@Zlength Z) (l))) (l)) )
).

Definition mpn_sub_1_entail_wit_6_1_non_alias :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) >= b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg rp (0 + 1 ) n )
  **  (((rp + (i * sizeof(UINT)))) # UInt  |-> ((Znth i l 0) - b0 ))
  **  (UIntArray.full ap n l )
|--
  EX (l': (@list Z))  (val1: Z)  (val2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l' )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (((Znth i l 0) - b0 ) <= UINT_MAX)) (PreH2 : (((Znth i l 0) - b0 ) >= 0)) (PreH3 : ((Znth i l 0) >= b0)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (((rp + (i * sizeof(UINT)))) # UInt  |-> ((Znth i l 0) - b0 ))
|--
  EX (l': (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (l')) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l' )
).

Definition mpn_sub_1_entail_wit_6_2_non_alias :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) < b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg rp (0 + 1 ) n )
  **  (((rp + (i * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) - b0 )) (32)))
  **  (UIntArray.full ap n l )
|--
  EX (l': (@list Z))  (val1: Z)  (val2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l' )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) - b0 )) (32)) <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits (((Znth i l 0) - b0 )) (32)) >= 0)) (PreH3 : ((Znth i l 0) < b0)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (((rp + (i * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) - b0 )) (32)))
|--
  EX (l': (@list Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (l')) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b0 )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l' )
).

Definition mpn_sub_1_return_wit_1_rp_eq_ap :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1)) (PreH6 : (rp = ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH15 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  EX (val': Z) ,
  “ ((val' - (b * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1)) (PreH6 : (rp = ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH15 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  EX (val': Z) ,
  “ ((val' - (b * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )
).

Definition mpn_sub_1_return_wit_2_non_alias :=
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1)) (PreH6 : (rp <> ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH15 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (val': Z) ,
  “ ((val' - (b * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )
) \/
(
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1)) (PreH6 : (rp <> ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH15 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
|--
  EX (val': Z) ,
  “ ((val' - (b * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )
).

Definition mpn_sub_1_partial_solve_wit_1_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : (n > 0)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)),
  (mpd_store_Z UINT_MOD ap val n )
|--
  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
.

Definition mpn_sub_1_partial_solve_wit_2_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z)  (PreH1 : (rp <> ap)) (PreH2 : (n > 0)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)),
  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )
|--
  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_sub_1_partial_solve_wit_3_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (rp = ap)) (PreH5 : (n > 0)) (PreH6 : (b = b0)) (PreH7 : (0 <= b0)) (PreH8 : (b0 <= UINT_MAX)),
  (UIntArray.full ap n l )
|--
  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (UIntArray.full ap n l )
.

Definition mpn_sub_1_partial_solve_wit_4_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (n >= 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (rp = ap)) (PreH6 : (n > 0)) (PreH7 : (b = b0)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT_MAX)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.seg ap 0 0 (@nil Z) )
  **  (UIntArray.seg ap 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = rp) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  ((( &( "ap" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_partial_solve_wit_5_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (0 <= b0)) (PreH2 : (b0 <= UINT_MAX)) (PreH3 : (i = 0)) (PreH4 : (rp = ap)) (PreH5 : (n > 0)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
.

Definition mpn_sub_1_partial_solve_wit_6_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp = ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (rp = ap) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  (UIntArray.missing_i ap i i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
.

Definition mpn_sub_1_partial_solve_wit_7_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (0 <= b0)) (PreH2 : (b0 <= UINT_MAX)) (PreH3 : (i = 0)) (PreH4 : (rp <> ap)) (PreH5 : (n > 0)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i ap i 0 n l )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_sub_1_partial_solve_wit_8_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0)) (PreH2 : (rp = ap)) (PreH3 : (0 <= b0)) (PreH4 : (b0 <= UINT_MAX)) (PreH5 : (i = 0)) (PreH6 : (rp = ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0) ”
  &&  “ (rp = ap) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
.

Definition mpn_sub_1_partial_solve_wit_9_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0)) (PreH2 : (rp = ap)) (PreH3 : (0 <= b0)) (PreH4 : (b0 <= UINT_MAX)) (PreH5 : (i = 0)) (PreH6 : (rp = ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0) ”
  &&  “ (rp = ap) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
.

Definition mpn_sub_1_partial_solve_wit_10_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b0) ”
  &&  “ (rp = ap) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
.

Definition mpn_sub_1_partial_solve_wit_11_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0)) (PreH3 : (rp = ap)) (PreH4 : (0 <= b0)) (PreH5 : (b0 <= UINT_MAX)) (PreH6 : (i = 0)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b0) ”
  &&  “ (rp = ap) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 0 (@nil Z) )
.

Definition mpn_sub_1_partial_solve_wit_12_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) >= b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ ((Znth i l 0) >= b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_missing_i rp i 0 n )
  **  (UIntArray.full ap n l )
.

Definition mpn_sub_1_partial_solve_wit_13_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : ((Znth i l 0) < b0)) (PreH2 : (0 <= b0)) (PreH3 : (b0 <= UINT_MAX)) (PreH4 : (i = 0)) (PreH5 : (rp <> ap)) (PreH6 : (n > 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ ((Znth i l 0) < b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  “ (i = 0) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_missing_i rp i 0 n )
  **  (UIntArray.full ap n l )
.

Definition mpn_sub_1_partial_solve_wit_14_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b) ”
  &&  “ (rp = ap) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_15_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b)) (PreH3 : (rp = ap)) (PreH4 : (i < n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1)) (PreH9 : (rp = ap)) (PreH10 : (n > 0)) (PreH11 : (((@Zlength Z) (l')) = i)) (PreH12 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH13 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH14 : (list_within_bound UINT_MOD l' )) (PreH15 : (list_within_bound UINT_MOD l )) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH18 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b) ”
  &&  “ (rp = ap) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_16_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) >= b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l 0) >= b) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_17_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth i l 0) < b)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp <> ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l 0) < b) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_18_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b)) (PreH2 : (rp = ap)) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1)) (PreH8 : (rp = ap)) (PreH9 : (n > 0)) (PreH10 : (((@Zlength Z) (l')) = i)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH12 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH13 : (list_within_bound UINT_MOD l' )) (PreH14 : (list_within_bound UINT_MOD l )) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH17 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) < b) ”
  &&  “ (rp = ap) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_19_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b)) (PreH2 : (rp = ap)) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1)) (PreH8 : (rp = ap)) (PreH9 : (n > 0)) (PreH10 : (((@Zlength Z) (l')) = i)) (PreH11 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH12 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH13 : (list_within_bound UINT_MOD l' )) (PreH14 : (list_within_bound UINT_MOD l )) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH17 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (rp = ap) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0) >= b) ”
  &&  “ (rp = ap) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_20_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (rp = ap)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1)) (PreH7 : (rp = ap)) (PreH8 : (n > 0)) (PreH9 : (((@Zlength Z) (l')) = i)) (PreH10 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH11 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH12 : (list_within_bound UINT_MOD l' )) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH16 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
|--
  “ (rp = ap) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) 0))
  **  (UIntArray.missing_i ap i i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_partial_solve_wit_21_non_alias :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1)) (PreH6 : (rp <> ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH15 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i ap i 0 n l )
  **  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_sub_1_partial_solve_wit_22_rp_eq_ap :=
forall (val: Z) (b0: Z) (rp: Z) (ap: Z) (n: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1)) (PreH6 : (rp = ap)) (PreH7 : (n > 0)) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH15 : ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 ))),
  (UIntArray.seg rp 0 i l' )
  **  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1) ”
  &&  “ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ ((val2 - (b * (Z.pow (UINT_MOD) (i)) ) ) = (val1 - b0 )) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
  **  (UIntArray.seg rp 0 i l' )
.

Definition mpn_sub_1_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
) \/
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
).

Definition mpn_sub_1_which_implies_wit_2 :=
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
) \/
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
).

Definition mpn_sub_1_which_implies_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (ap: Z)  (PreH1 : (n >= 0)),
  (UIntArray.full ap n l )
|--
  “ (n >= 0) ”
  &&  (UIntArray.seg ap 0 0 (@nil Z) )
  **  (UIntArray.seg ap 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
) \/
(
forall (l: (@list Z)) (n: Z) (ap: Z)  (PreH1 : (n >= 0)),
  (UIntArray.full ap n l )
|--
  (UIntArray.seg ap 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
).

Definition mpn_sub_1_which_implies_wit_3_split_goal_spatial :=
forall (l: (@list Z)) (n: Z) (ap: Z)  (PreH1 : (n >= 0)),
  (UIntArray.full ap n l )
|--
  (UIntArray.seg ap 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_which_implies_wit_4 :=
forall (l: (@list Z)) (rp: Z) (ap: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg ap 0 0 (@nil Z) )
  **  (UIntArray.seg ap 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg rp 0 0 (@nil Z) )
  **  (UIntArray.seg rp 0 ((@Zlength Z) (l)) ((@sublist Z) (0) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_which_implies_wit_5 :=
forall (rp: Z) (ap: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_which_implies_wit_6 :=
forall (rp: Z) (ap: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_which_implies_wit_7 :=
forall (rp: Z) (ap: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
.

Definition mpn_sub_1_which_implies_wit_8 :=
forall (rp: Z) (ap: Z) (l: (@list Z)) (i: Z)  (PreH1 : (rp = ap)),
  (UIntArray.seg rp i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
|--
  “ (rp = ap) ”
  &&  (UIntArray.seg ap i ((@Zlength Z) (l)) ((@sublist Z) (i) (((@Zlength Z) (l))) (l)) )
.

(* Shallow FunAssertion specs for mpn_sub_1. *)
Definition mpn_sub_1_sig : FuncSig := ([ * u32;  * u32; i32; u32], u32)%ctype.

Definition mpn_sub_1_basic : naive_C_Rules.Spec mpn_sub_1_sig :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.

Definition mpn_sub_1_rp_eq_ap : naive_C_Rules.Spec mpn_sub_1_sig :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )))
  F.

Definition mpn_sub_1_non_alias : naive_C_Rules.Spec mpn_sub_1_sig :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.

Definition mpn_sub_1_non_alias_entail_basic :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) ,
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n ))
|--
EX (val_2: Z) (b0: Z) ,
  (“ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_2 n )
  **  (UIntArray.undef_full rp n ))
  **
  (ALL (retval: Z),
  (EX (val'_2: Z) ,
  “ ((val'_2 - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_2 - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val_2 n )
  **  (mpd_store_Z UINT_MOD rp val'_2 n ))
  -*
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_sub_1_safety_wit_1_rp_eq_ap : mpn_sub_1_safety_wit_1_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_2_non_alias : mpn_sub_1_safety_wit_2_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_3_rp_eq_ap : mpn_sub_1_safety_wit_3_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_4_rp_eq_ap : mpn_sub_1_safety_wit_4_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_5_rp_eq_ap : mpn_sub_1_safety_wit_5_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_6_rp_eq_ap : mpn_sub_1_safety_wit_6_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_7_non_alias : mpn_sub_1_safety_wit_7_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_8_non_alias : mpn_sub_1_safety_wit_8_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_9_non_alias : mpn_sub_1_safety_wit_9_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_10_non_alias : mpn_sub_1_safety_wit_10_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_11_rp_eq_ap : mpn_sub_1_safety_wit_11_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_12_rp_eq_ap : mpn_sub_1_safety_wit_12_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_13_rp_eq_ap : mpn_sub_1_safety_wit_13_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_14_rp_eq_ap : mpn_sub_1_safety_wit_14_rp_eq_ap.
Axiom proof_of_mpn_sub_1_safety_wit_15_non_alias : mpn_sub_1_safety_wit_15_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_16_non_alias : mpn_sub_1_safety_wit_16_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_17_non_alias : mpn_sub_1_safety_wit_17_non_alias.
Axiom proof_of_mpn_sub_1_safety_wit_18_non_alias : mpn_sub_1_safety_wit_18_non_alias.
Axiom proof_of_mpn_sub_1_entail_wit_1_rp_eq_ap : mpn_sub_1_entail_wit_1_rp_eq_ap.
Axiom proof_of_mpn_sub_1_entail_wit_2_non_alias : mpn_sub_1_entail_wit_2_non_alias.
Axiom proof_of_mpn_sub_1_entail_wit_3_1_rp_eq_ap : mpn_sub_1_entail_wit_3_1_rp_eq_ap.
Axiom proof_of_mpn_sub_1_entail_wit_3_2_rp_eq_ap : mpn_sub_1_entail_wit_3_2_rp_eq_ap.
Axiom proof_of_mpn_sub_1_entail_wit_4_1_non_alias : mpn_sub_1_entail_wit_4_1_non_alias.
Axiom proof_of_mpn_sub_1_entail_wit_4_2_non_alias : mpn_sub_1_entail_wit_4_2_non_alias.
Axiom proof_of_mpn_sub_1_entail_wit_5_1_rp_eq_ap : mpn_sub_1_entail_wit_5_1_rp_eq_ap.
Axiom proof_of_mpn_sub_1_entail_wit_5_2_rp_eq_ap : mpn_sub_1_entail_wit_5_2_rp_eq_ap.
Axiom proof_of_mpn_sub_1_entail_wit_6_1_non_alias : mpn_sub_1_entail_wit_6_1_non_alias.
Axiom proof_of_mpn_sub_1_entail_wit_6_2_non_alias : mpn_sub_1_entail_wit_6_2_non_alias.
Axiom proof_of_mpn_sub_1_return_wit_1_rp_eq_ap : mpn_sub_1_return_wit_1_rp_eq_ap.
Axiom proof_of_mpn_sub_1_return_wit_2_non_alias : mpn_sub_1_return_wit_2_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_1_rp_eq_ap : mpn_sub_1_partial_solve_wit_1_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_2_non_alias : mpn_sub_1_partial_solve_wit_2_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_3_rp_eq_ap : mpn_sub_1_partial_solve_wit_3_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_4_rp_eq_ap : mpn_sub_1_partial_solve_wit_4_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_5_rp_eq_ap : mpn_sub_1_partial_solve_wit_5_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_6_rp_eq_ap : mpn_sub_1_partial_solve_wit_6_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_7_non_alias : mpn_sub_1_partial_solve_wit_7_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_8_rp_eq_ap : mpn_sub_1_partial_solve_wit_8_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_9_rp_eq_ap : mpn_sub_1_partial_solve_wit_9_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_10_rp_eq_ap : mpn_sub_1_partial_solve_wit_10_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_11_rp_eq_ap : mpn_sub_1_partial_solve_wit_11_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_12_non_alias : mpn_sub_1_partial_solve_wit_12_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_13_non_alias : mpn_sub_1_partial_solve_wit_13_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_14_rp_eq_ap : mpn_sub_1_partial_solve_wit_14_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_15_rp_eq_ap : mpn_sub_1_partial_solve_wit_15_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_16_non_alias : mpn_sub_1_partial_solve_wit_16_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_17_non_alias : mpn_sub_1_partial_solve_wit_17_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_18_rp_eq_ap : mpn_sub_1_partial_solve_wit_18_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_19_rp_eq_ap : mpn_sub_1_partial_solve_wit_19_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_20_rp_eq_ap : mpn_sub_1_partial_solve_wit_20_rp_eq_ap.
Axiom proof_of_mpn_sub_1_partial_solve_wit_21_non_alias : mpn_sub_1_partial_solve_wit_21_non_alias.
Axiom proof_of_mpn_sub_1_partial_solve_wit_22_rp_eq_ap : mpn_sub_1_partial_solve_wit_22_rp_eq_ap.
Axiom proof_of_mpn_sub_1_which_implies_wit_1 : mpn_sub_1_which_implies_wit_1.
Axiom proof_of_mpn_sub_1_which_implies_wit_2 : mpn_sub_1_which_implies_wit_2.
Axiom proof_of_mpn_sub_1_which_implies_wit_3 : mpn_sub_1_which_implies_wit_3.
Axiom proof_of_mpn_sub_1_which_implies_wit_4 : mpn_sub_1_which_implies_wit_4.
Axiom proof_of_mpn_sub_1_which_implies_wit_5 : mpn_sub_1_which_implies_wit_5.
Axiom proof_of_mpn_sub_1_which_implies_wit_6 : mpn_sub_1_which_implies_wit_6.
Axiom proof_of_mpn_sub_1_which_implies_wit_7 : mpn_sub_1_which_implies_wit_7.
Axiom proof_of_mpn_sub_1_which_implies_wit_8 : mpn_sub_1_which_implies_wit_8.
Axiom proof_of_mpn_sub_1_non_alias_entail_basic : mpn_sub_1_non_alias_entail_basic.

End VC_Correct.
