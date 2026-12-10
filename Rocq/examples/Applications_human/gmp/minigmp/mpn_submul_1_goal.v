From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_submul_1.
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
End mpn_submul_1.
Module gmp_umul_ppmm.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32], void)%ctype
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) =>
  (((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)))
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) (_ : unit) =>
  (EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)))
  F.
End gmp_umul_ppmm.
End Specs.

Module FnPtrSpec.
Module mpn_submul_1.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_submul_1" ) ) Specs.mpn_submul_1.default.
End mpn_submul_1.
Module gmp_umul_ppmm.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End gmp_umul_ppmm.
End FnPtrSpec.

(*----- Function mpn_submul_1 -----*)

Definition mpn_submul_1_safety_wit_1 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "cl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  (UIntArray.full rp n l_rp )
  **  (UIntArray.full up n l_up )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_submul_1_safety_wit_2 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "cl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  (UIntArray.full rp n l_rp )
  **  (UIntArray.full up n l_up )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_submul_1_safety_wit_3 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> ((0 + hpl ) + 0 ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_submul_1_safety_wit_4 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> ((0 + hpl ) + 0 ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_submul_1_safety_wit_5 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits (((0 + hpl ) + 1 )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_submul_1_safety_wit_6 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits (((0 + hpl ) + 1 )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_submul_1_safety_wit_7 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> ((unsigned_last_nbits ((1 + hpl )) (32)) + 0 ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_submul_1_safety_wit_8 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> ((unsigned_last_nbits ((1 + hpl )) (32)) + 0 ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_submul_1_safety_wit_9 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_submul_1_safety_wit_10 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_submul_1_entail_wit_1 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp n l_rp )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = 0) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_up)))) * vl ) )) ”
  &&  (UIntArray.seg rp 0 0 l_done )
  **  (UIntArray.seg rp 0 n ((@sublist Z) (0) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp n l_rp )
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) - (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_up)))) * vl ) )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (UIntArray.seg rp 0 n ((@sublist Z) (0) (n) (l_rp)) )
).

Definition mpn_submul_1_entail_wit_1_split_goal_1 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp n l_rp )
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) - (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_up)))) * vl ) )) ”
.

Definition mpn_submul_1_entail_wit_1_split_goal_2 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp n l_rp )
|--
  “ (list_within_bound UINT_MOD (@nil Z) ) ”
.

Definition mpn_submul_1_entail_wit_1_split_goal_3 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp n l_rp )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition mpn_submul_1_entail_wit_1_split_goal_spatial :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l_rp)) = n)) (PreH6 : (((@Zlength Z) (l_up)) = n)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (list_within_bound UINT_MOD l_up )),
  (UIntArray.full rp n l_rp )
|--
  (UIntArray.seg rp 0 n ((@sublist Z) (0) (n) (l_rp)) )
.

Definition mpn_submul_1_entail_wit_2 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl ))) (PreH2 : (i < n)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (((@Zlength Z) (l_done)) = i)) (PreH10 : (((@Zlength Z) (l_rp)) = n)) (PreH11 : (((@Zlength Z) (l_up)) = n)) (PreH12 : (list_within_bound UINT_MOD l_done )) (PreH13 : (list_within_bound UINT_MOD l_rp )) (PreH14 : (list_within_bound UINT_MOD l_up )) (PreH15 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l_up )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l_up 0))
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ ((Znth i l_up 0) <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ ((Znth i l_up 0) >= 0) ”
  &&  “ (cl >= 0) ”
  &&  “ (vl >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l_up )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l_up 0))
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
.

Definition mpn_submul_1_entail_wit_3 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w0_value)) (PreH2 : (w0_value <= UINT_MAX)) (PreH3 : ((Znth i l_up 0) <= UINT_MAX)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : ((Znth i l_up 0) >= 0)) (PreH6 : (cl >= 0)) (PreH7 : (vl >= 0)) (PreH8 : (w1_value >= 0)) (PreH9 : (i <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl ))) (PreH14 : (i < n)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= cl)) (PreH20 : (cl <= UINT_MAX)) (PreH21 : (((@Zlength Z) (l_done)) = i)) (PreH22 : (((@Zlength Z) (l_rp)) = n)) (PreH23 : (((@Zlength Z) (l_up)) = n)) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : (list_within_bound UINT_MOD l_rp )) (PreH26 : (list_within_bound UINT_MOD l_up )) (PreH27 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l_up )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l_up 0))
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ ((Znth i l_up 0) <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ ((Znth i l_up 0) >= 0) ”
  &&  “ (cl >= 0) ”
  &&  “ (vl >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  (UIntArray.full up n l_up )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l_up 0))
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
.

Definition mpn_submul_1_entail_wit_4 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w1_value)) (PreH2 : (w1_value <= UINT_MAX)) (PreH3 : (w0_value >= 0)) (PreH4 : (0 <= w0_value)) (PreH5 : (w0_value <= UINT_MAX)) (PreH6 : ((Znth i l_up 0) <= UINT_MAX)) (PreH7 : (w1_value <= UINT_MAX)) (PreH8 : ((Znth i l_up 0) >= 0)) (PreH9 : (cl >= 0)) (PreH10 : (vl >= 0)) (PreH11 : (w1_value >= 0)) (PreH12 : (i <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl ))) (PreH17 : (i < n)) (PreH18 : (0 <= vl)) (PreH19 : (vl <= UINT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= cl)) (PreH23 : (cl <= UINT_MAX)) (PreH24 : (((@Zlength Z) (l_done)) = i)) (PreH25 : (((@Zlength Z) (l_rp)) = n)) (PreH26 : (((@Zlength Z) (l_up)) = n)) (PreH27 : (list_within_bound UINT_MOD l_done )) (PreH28 : (list_within_bound UINT_MOD l_rp )) (PreH29 : (list_within_bound UINT_MOD l_up )) (PreH30 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.full up n l_up )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l_up 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  (UIntArray.seg rp 0 i l_done_2 )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w1_value)) (PreH2 : (w1_value <= UINT_MAX)) (PreH3 : (w0_value >= 0)) (PreH4 : (0 <= w0_value)) (PreH5 : (w0_value <= UINT_MAX)) (PreH6 : ((Znth i l_up 0) <= UINT_MAX)) (PreH7 : (w1_value <= UINT_MAX)) (PreH8 : ((Znth i l_up 0) >= 0)) (PreH9 : (cl >= 0)) (PreH10 : (vl >= 0)) (PreH11 : (w1_value >= 0)) (PreH12 : (i <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl ))) (PreH17 : (i < n)) (PreH18 : (0 <= vl)) (PreH19 : (vl <= UINT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= cl)) (PreH23 : (cl <= UINT_MAX)) (PreH24 : (((@Zlength Z) (l_done)) = i)) (PreH25 : (((@Zlength Z) (l_rp)) = n)) (PreH26 : (((@Zlength Z) (l_up)) = n)) (PreH27 : (list_within_bound UINT_MOD l_done )) (PreH28 : (list_within_bound UINT_MOD l_rp )) (PreH29 : (list_within_bound UINT_MOD l_up )) (PreH30 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  TT && emp 
|--
  “ (((w1_value * UINT_MOD ) + w0_value ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  emp
).

Definition mpn_submul_1_entail_wit_4_split_goal_1 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w1_value)) (PreH2 : (w1_value <= UINT_MAX)) (PreH3 : (w0_value >= 0)) (PreH4 : (0 <= w0_value)) (PreH5 : (w0_value <= UINT_MAX)) (PreH6 : ((Znth i l_up 0) <= UINT_MAX)) (PreH7 : (w1_value <= UINT_MAX)) (PreH8 : ((Znth i l_up 0) >= 0)) (PreH9 : (cl >= 0)) (PreH10 : (vl >= 0)) (PreH11 : (w1_value >= 0)) (PreH12 : (i <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l_up 0) * vl ))) (PreH17 : (i < n)) (PreH18 : (0 <= vl)) (PreH19 : (vl <= UINT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= cl)) (PreH23 : (cl <= UINT_MAX)) (PreH24 : (((@Zlength Z) (l_done)) = i)) (PreH25 : (((@Zlength Z) (l_rp)) = n)) (PreH26 : (((@Zlength Z) (l_up)) = n)) (PreH27 : (list_within_bound UINT_MOD l_done )) (PreH28 : (list_within_bound UINT_MOD l_rp )) (PreH29 : (list_within_bound UINT_MOD l_up )) (PreH30 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (((w1_value * UINT_MOD ) + w0_value ) = (((@Znth Z) (i) (l_up) (0)) * vl ))
.

Definition mpn_submul_1_entail_wit_5_1 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((0 + hpl ) + 0 )) ”
  &&  “ (((0 + hpl ) + 0 ) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - (((0 + hpl ) + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  (UIntArray.seg rp 0 i l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((0 + hpl ) + 0 )) ”
  &&  “ (((0 + hpl ) + 0 ) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - (((0 + hpl ) + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
).

Definition mpn_submul_1_entail_wit_5_2 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (unsigned_last_nbits (((0 + hpl ) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((0 + hpl ) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - ((unsigned_last_nbits (((0 + hpl ) + 1 )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  (UIntArray.seg rp 0 i l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (unsigned_last_nbits (((0 + hpl ) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((0 + hpl ) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - ((unsigned_last_nbits (((0 + hpl ) + 1 )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
).

Definition mpn_submul_1_entail_wit_5_3 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((unsigned_last_nbits ((1 + hpl )) (32)) + 0 )) ”
  &&  “ (((unsigned_last_nbits ((1 + hpl )) (32)) + 0 ) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - (((unsigned_last_nbits ((1 + hpl )) (32)) + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  (UIntArray.seg rp 0 i l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((unsigned_last_nbits ((1 + hpl )) (32)) + 0 )) ”
  &&  “ (((unsigned_last_nbits ((1 + hpl )) (32)) + 0 ) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - (((unsigned_last_nbits ((1 + hpl )) (32)) + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
).

Definition mpn_submul_1_entail_wit_5_4 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> ((@Znth Z) (i) (l_up) (0)))
  **  ((( &( "rl" ) )) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - ((unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "rl" ) )) # UInt  |->_)
  **  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@replace_Znth Z) ((i - i )) ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32))) (((@sublist Z) (i) (n) (l_rp)))) )
  **  (UIntArray.seg rp 0 i l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done_2)) - ((unsigned_last_nbits (((unsigned_last_nbits ((1 + hpl )) (32)) + 1 )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_up)))) * vl ) )) ”
  &&  (UIntArray.seg rp 0 (i + 1 ) l_done_2 )
  **  (UIntArray.seg rp (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l_rp)) )
).

Definition mpn_submul_1_return_wit_1 :=
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (((@Zlength Z) (l_done)) = i)) (PreH9 : (((@Zlength Z) (l_rp)) = n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
|--
  EX (l_out: (@list Z))  (val_out: Z) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_out)) = val_out) ”
  &&  “ ((val_out - (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_rp)) - ((list_to_Z (UINT_MOD) (l_up)) * vl ) )) ”
  &&  (UIntArray.full rp n l_out )
  **  (UIntArray.full up n l_up )
) \/
(
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (((@Zlength Z) (l_done)) = i)) (PreH9 : (((@Zlength Z) (l_rp)) = n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_rp)) - ((list_to_Z (UINT_MOD) (l_up)) * vl ) )) ”
  &&  emp
).

Definition mpn_submul_1_return_wit_1_split_goal_1 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (((@Zlength Z) (l_done)) = i)) (PreH9 : (((@Zlength Z) (l_rp)) = n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_rp)) - ((list_to_Z (UINT_MOD) (l_up)) * vl ) )) ”
.

Definition mpn_submul_1_return_wit_1_split_goal_spatial :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (((@Zlength Z) (l_done)) = i)) (PreH9 : (((@Zlength Z) (l_rp)) = n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  TT && emp 
.

Definition mpn_submul_1_partial_solve_wit_1 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (((@Zlength Z) (l_done)) = i)) (PreH9 : (((@Zlength Z) (l_rp)) = n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
|--
  “ (i < n) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  (((up + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_up 0))
  **  (UIntArray.missing_i up i 0 n l_up )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
.

Definition mpn_submul_1_partial_solve_wit_2 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (((@Zlength Z) (l_done)) = i)) (PreH9 : (((@Zlength Z) (l_rp)) = n)) (PreH10 : (((@Zlength Z) (l_up)) = n)) (PreH11 : (list_within_bound UINT_MOD l_done )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (list_within_bound UINT_MOD l_up )) (PreH14 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))),
  (UIntArray.full up n l_up )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
|--
  “ (i < n) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  (UIntArray.full up n l_up )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
.

Definition mpn_submul_1_partial_solve_wit_3 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (0 <= lpl)) (PreH9 : (lpl <= UINT_MAX)) (PreH10 : (0 <= hpl)) (PreH11 : (hpl <= UINT_MAX)) (PreH12 : (((@Zlength Z) (l_done)) = i)) (PreH13 : (((@Zlength Z) (l_rp)) = n)) (PreH14 : (((@Zlength Z) (l_up)) = n)) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (list_within_bound UINT_MOD l_rp )) (PreH17 : (list_within_bound UINT_MOD l_up )) (PreH18 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH19 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
|--
  “ ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.missing_i rp i i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_submul_1_partial_solve_wit_4 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= vl)) (PreH3 : (vl <= UINT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= cl)) (PreH7 : (cl <= UINT_MAX)) (PreH8 : (0 <= lpl)) (PreH9 : (lpl <= UINT_MAX)) (PreH10 : (0 <= hpl)) (PreH11 : (hpl <= UINT_MAX)) (PreH12 : (((@Zlength Z) (l_done)) = i)) (PreH13 : (((@Zlength Z) (l_rp)) = n)) (PreH14 : (((@Zlength Z) (l_up)) = n)) (PreH15 : (list_within_bound UINT_MOD l_done )) (PreH16 : (list_within_bound UINT_MOD l_rp )) (PreH17 : (list_within_bound UINT_MOD l_up )) (PreH18 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH19 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.full up n l_up )
|--
  “ ((unsigned_last_nbits ((lpl + cl )) (32)) < cl) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))
  **  (UIntArray.missing_i rp i i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_submul_1_partial_solve_wit_5 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0)) ”
  &&  “ ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_submul_1_partial_solve_wit_6 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0)) ”
  &&  “ ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_submul_1_partial_solve_wit_7 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) <= (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0)) ”
  &&  “ ((unsigned_last_nbits ((lpl + cl )) (32)) < cl) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
.

Definition mpn_submul_1_partial_solve_wit_8 :=
forall (l_rp: (@list Z)) (l_up: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_done: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0))) (PreH2 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cl)) (PreH8 : (cl <= UINT_MAX)) (PreH9 : (0 <= lpl)) (PreH10 : (lpl <= UINT_MAX)) (PreH11 : (0 <= hpl)) (PreH12 : (hpl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l_done)) = i)) (PreH14 : (((@Zlength Z) (l_rp)) = n)) (PreH15 : (((@Zlength Z) (l_up)) = n)) (PreH16 : (list_within_bound UINT_MOD l_done )) (PreH17 : (list_within_bound UINT_MOD l_rp )) (PreH18 : (list_within_bound UINT_MOD l_up )) (PreH19 : (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) ))) (PreH20 : (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl ))),
  (UIntArray.seg rp i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
|--
  “ ((unsigned_last_nbits (((Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0) - (unsigned_last_nbits ((lpl + cl )) (32)) )) (32)) > (Znth (i - i ) ((@sublist Z) (i) (n) (l_rp)) 0)) ”
  &&  “ ((unsigned_last_nbits ((lpl + cl )) (32)) < cl) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_done)) = i) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_done)) - (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_rp)))) - ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_up)))) * vl ) )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = (((@Znth Z) (i) (l_up) (0)) * vl )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i rp i i n ((@sublist Z) (i) (n) (l_rp)) )
  **  (UIntArray.seg rp 0 i l_done )
  **  (UIntArray.full up n l_up )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_submul_1_safety_wit_1 : mpn_submul_1_safety_wit_1.
Axiom proof_of_mpn_submul_1_safety_wit_2 : mpn_submul_1_safety_wit_2.
Axiom proof_of_mpn_submul_1_safety_wit_3 : mpn_submul_1_safety_wit_3.
Axiom proof_of_mpn_submul_1_safety_wit_4 : mpn_submul_1_safety_wit_4.
Axiom proof_of_mpn_submul_1_safety_wit_5 : mpn_submul_1_safety_wit_5.
Axiom proof_of_mpn_submul_1_safety_wit_6 : mpn_submul_1_safety_wit_6.
Axiom proof_of_mpn_submul_1_safety_wit_7 : mpn_submul_1_safety_wit_7.
Axiom proof_of_mpn_submul_1_safety_wit_8 : mpn_submul_1_safety_wit_8.
Axiom proof_of_mpn_submul_1_safety_wit_9 : mpn_submul_1_safety_wit_9.
Axiom proof_of_mpn_submul_1_safety_wit_10 : mpn_submul_1_safety_wit_10.
Axiom proof_of_mpn_submul_1_entail_wit_1 : mpn_submul_1_entail_wit_1.
Axiom proof_of_mpn_submul_1_entail_wit_2 : mpn_submul_1_entail_wit_2.
Axiom proof_of_mpn_submul_1_entail_wit_3 : mpn_submul_1_entail_wit_3.
Axiom proof_of_mpn_submul_1_entail_wit_4 : mpn_submul_1_entail_wit_4.
Axiom proof_of_mpn_submul_1_entail_wit_5_1 : mpn_submul_1_entail_wit_5_1.
Axiom proof_of_mpn_submul_1_entail_wit_5_2 : mpn_submul_1_entail_wit_5_2.
Axiom proof_of_mpn_submul_1_entail_wit_5_3 : mpn_submul_1_entail_wit_5_3.
Axiom proof_of_mpn_submul_1_entail_wit_5_4 : mpn_submul_1_entail_wit_5_4.
Axiom proof_of_mpn_submul_1_return_wit_1 : mpn_submul_1_return_wit_1.
Axiom proof_of_mpn_submul_1_partial_solve_wit_1 : mpn_submul_1_partial_solve_wit_1.
Axiom proof_of_mpn_submul_1_partial_solve_wit_2 : mpn_submul_1_partial_solve_wit_2.
Axiom proof_of_mpn_submul_1_partial_solve_wit_3 : mpn_submul_1_partial_solve_wit_3.
Axiom proof_of_mpn_submul_1_partial_solve_wit_4 : mpn_submul_1_partial_solve_wit_4.
Axiom proof_of_mpn_submul_1_partial_solve_wit_5 : mpn_submul_1_partial_solve_wit_5.
Axiom proof_of_mpn_submul_1_partial_solve_wit_6 : mpn_submul_1_partial_solve_wit_6.
Axiom proof_of_mpn_submul_1_partial_solve_wit_7 : mpn_submul_1_partial_solve_wit_7.
Axiom proof_of_mpn_submul_1_partial_solve_wit_8 : mpn_submul_1_partial_solve_wit_8.

End VC_Correct.
