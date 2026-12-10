From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_copyi.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )))
  F.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  (“ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d (n + off ) l )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )))
  F.
End mpn_copyi.
End Specs.

Module FnPtrSpec.
Module mpn_copyi.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.non_alias.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.shifted.
End mpn_copyi.
End FnPtrSpec.

(*----- Function mpn_copyi -----*)

Definition mpn_copyi_safety_wit_1_shifted :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.full d (n + off ) l )
|--
  “ ((False \/ (True /\ (off = 0))) \/ (True /\ (off > 0))) ”
.

Definition mpn_copyi_safety_wit_2_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off = 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (UIntArray.seg d 0 0 (@nil Z) )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_copyi_safety_wit_3_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off > 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (UIntArray.seg d 0 0 (@nil Z) )
  **  (UIntArray.seg d 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_copyi_safety_wit_4_non_alias :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.full s n l )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (UIntArray.undef_full d n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_copyi_safety_wit_5_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_copyi_safety_wit_6_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyi_safety_wit_7_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@replace_Znth Z) ((i - i )) ((Znth (i - i ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) 0)) (((@sublist Z) (i) ((i + 1 )) (l)))) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_copyi_safety_wit_8_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@replace_Znth Z) ((i - i )) ((Znth (i - i ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) 0)) (((@sublist Z) (i) ((i + 1 )) (l)))) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyi_safety_wit_9_non_alias :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_copyi_safety_wit_10_non_alias :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyi_entail_wit_1_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  (UIntArray.full d (n + off ) l )
|--
  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg d 0 0 (@nil Z) )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  (UIntArray.full d (n + off ) l )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
).

Definition mpn_copyi_entail_wit_1_off_zero_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  (UIntArray.full d (n + off ) l )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
.

Definition mpn_copyi_entail_wit_2_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  (UIntArray.full d (n + off ) l )
|--
  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg d 0 0 (@nil Z) )
  **  (UIntArray.seg d 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  (UIntArray.full d (n + off ) l )
|--
  (UIntArray.seg d 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l)) )
).

Definition mpn_copyi_entail_wit_2_off_pos_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : ((n + off ) <= INT_MAX)) (PreH3 : (off >= 0)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  (UIntArray.full d (n + off ) l )
|--
  (UIntArray.seg d 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l)) )
.

Definition mpn_copyi_entail_wit_3_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off = 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 0 (@nil Z) )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ (s = d) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg d 0 0 ((@sublist Z) (0) (0) (l)) )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off = 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ ((@nil Z) = ((@sublist Z) (0) (0) (l))) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_3_off_zero_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off = 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  ((@nil Z) = ((@sublist Z) (0) (0) (l)))
.

Definition mpn_copyi_entail_wit_4_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off > 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 0 (@nil Z) )
  **  (UIntArray.seg d 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l)) )
|--
  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg d 0 0 ((@sublist Z) (off) ((off + 0 )) (l)) )
  **  (UIntArray.seg d 0 (n + off ) ((@sublist Z) (0) ((n + off )) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off > 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ ((@nil Z) = ((@sublist Z) (off) ((off + 0 )) (l))) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_4_off_pos_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (off > 0)) (PreH2 : (n >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (s = (d + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = (n + off ))) (PreH6 : (list_within_bound UINT_MOD l )),
  ((@nil Z) = ((@sublist Z) (off) ((off + 0 )) (l)))
.

Definition mpn_copyi_entail_wit_5_non_alias :=
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  (UIntArray.full s n l )
  **  (UIntArray.undef_full d n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d 0 ((@sublist Z) (0) (0) (l)) )
  **  (UIntArray.undef_seg d 0 n )
  **  (UIntArray.full s n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (0 <= n) ”
  &&  “ (((@sublist Z) (0) (0) (l)) = (@nil Z)) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_5_non_alias_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  (0 <= n)
.

Definition mpn_copyi_entail_wit_5_non_alias_split_goal_2 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  (((@sublist Z) (0) (0) (l)) = (@nil Z))
.

Definition mpn_copyi_entail_wit_6_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  ((( &( "s" ) )) # Ptr  |-> d)
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ (s = d) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg d 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((i + 1 )) (l)) = ((@app Z) (((@sublist Z) (0) (i) (l))) (((@sublist Z) (i) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_6_off_zero_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (((@sublist Z) (0) ((i + 1 )) (l)) = ((@app Z) (((@sublist Z) (0) (i) (l))) (((@sublist Z) (i) ((i + 1 )) (l)))))
.

Definition mpn_copyi_entail_wit_7_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@replace_Znth Z) ((i - i )) ((Znth (i - i ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) 0)) (((@sublist Z) (i) ((i + 1 )) (l)))) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
|--
  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg d 0 (i + 1 ) ((@sublist Z) (off) ((off + (i + 1 ) )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
|--
  “ (((@sublist Z) (off) ((off + (i + 1 ) )) (l)) = ((@app Z) (((@sublist Z) (off) ((off + i )) (l))) (((@replace_Znth Z) ((i - i )) ((Znth (i - i ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) 0)) (((@sublist Z) (i) ((i + 1 )) (l))))))) ”
  &&  (UIntArray.seg d (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l)) )
).

Definition mpn_copyi_entail_wit_7_off_pos_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
|--
  “ (((@sublist Z) (off) ((off + (i + 1 ) )) (l)) = ((@app Z) (((@sublist Z) (off) ((off + i )) (l))) (((@replace_Znth Z) ((i - i )) ((Znth (i - i ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) 0)) (((@sublist Z) (i) ((i + 1 )) (l))))))) ”
.

Definition mpn_copyi_entail_wit_7_off_pos_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
|--
  (UIntArray.seg d (i + 1 ) (n + off ) ((@sublist Z) ((i + 1 )) ((n + off )) (l)) )
.

Definition mpn_copyi_entail_wit_8_non_alias :=
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l))) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_8_non_alias_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l)))
.

Definition mpn_copyi_return_wit_1_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.seg d i n ((@sublist Z) (i) (n) (l)) )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((0 + n )) (l)) = ((@app Z) (((@sublist Z) (0) (i) (l))) (((@sublist Z) (i) (n) (l))))) ”
  &&  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )
).

Definition mpn_copyi_return_wit_1_off_zero_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (((@sublist Z) (0) ((0 + n )) (l)) = ((@app Z) (((@sublist Z) (0) (i) (l))) (((@sublist Z) (i) (n) (l)))))
.

Definition mpn_copyi_return_wit_1_off_zero_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )
.

Definition mpn_copyi_return_wit_2_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off > 0)) (PreH3 : (n >= 0)) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (s = (d + (off * sizeof(UINT))))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (l)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (off > 0)) (PreH11 : (n >= 0)) (PreH12 : ((n + off ) <= INT_MAX)) (PreH13 : (s = (d + (off * sizeof(UINT))))) (PreH14 : (((@Zlength Z) (l)) = (n + off ))) (PreH15 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
  **  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off > 0)) (PreH3 : (n >= 0)) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (s = (d + (off * sizeof(UINT))))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (l)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (off > 0)) (PreH11 : (n >= 0)) (PreH12 : ((n + off ) <= INT_MAX)) (PreH13 : (s = (d + (off * sizeof(UINT))))) (PreH14 : (((@Zlength Z) (l)) = (n + off ))) (PreH15 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
  **  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )
).

Definition mpn_copyi_return_wit_2_off_pos_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (off > 0)) (PreH3 : (n >= 0)) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (s = (d + (off * sizeof(UINT))))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (l)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (off > 0)) (PreH11 : (n >= 0)) (PreH12 : ((n + off ) <= INT_MAX)) (PreH13 : (s = (d + (off * sizeof(UINT))))) (PreH14 : (((@Zlength Z) (l)) = (n + off ))) (PreH15 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
  **  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )
.

Definition mpn_copyi_return_wit_3_non_alias :=
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
  **  (UIntArray.full s n l )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )
) \/
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.full s n l )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )
).

Definition mpn_copyi_return_wit_3_non_alias_split_goal_spatial :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.full s n l )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )
.

Definition mpn_copyi_partial_solve_wit_1_non_alias :=
forall (val: Z) (d: Z) (s: Z) (n: Z) ,
  (mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )
.

Definition mpn_copyi_partial_solve_wit_2_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.seg d i n ((@sublist Z) (i) (n) (l)) )
|--
  “ (d = d) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (i < n) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ (s = d) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> d)
  **  (UIntArray.seg d i n ((@sublist Z) (i) (n) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
.

Definition mpn_copyi_partial_solve_wit_3_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off > 0)) (PreH3 : (n >= 0)) (PreH4 : ((n + off ) <= INT_MAX)) (PreH5 : (s = (d + (off * sizeof(UINT))))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (l)) = (n + off ))) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (off > 0)) (PreH11 : (n >= 0)) (PreH12 : ((n + off ) <= INT_MAX)) (PreH13 : (s = (d + (off * sizeof(UINT))))) (PreH14 : (((@Zlength Z) (l)) = (n + off ))) (PreH15 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
  **  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (i < n) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
.

Definition mpn_copyi_partial_solve_wit_4_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (d = d)) (PreH2 : (i < n)) (PreH3 : (off = 0)) (PreH4 : (n >= 0)) (PreH5 : (s = d)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (off = 0)) (PreH11 : (n >= 0)) (PreH12 : ((n + off ) <= INT_MAX)) (PreH13 : (s = (d + (off * sizeof(UINT))))) (PreH14 : (((@Zlength Z) (l)) = (n + off ))) (PreH15 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (i < n) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ (s = d) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((d + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) (i) ((i + 1 )) (l)) 0))
  **  (UIntArray.missing_i d i i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
.

Definition mpn_copyi_partial_solve_wit_5_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (off = 0)) (PreH3 : (n >= 0)) (PreH4 : (s = d)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (off = 0)) (PreH10 : (n >= 0)) (PreH11 : ((n + off ) <= INT_MAX)) (PreH12 : (s = (d + (off * sizeof(UINT))))) (PreH13 : (((@Zlength Z) (l)) = (n + off ))) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (i < n) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ (s = d) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off = 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((d + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i d i i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (0) (i) (l)) )
.

Definition mpn_copyi_partial_solve_wit_6_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
|--
  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (i < n) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((s + (i * sizeof(UINT)))) # UInt  |-> (Znth (i - i ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) 0))
  **  (UIntArray.missing_i s i i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
.

Definition mpn_copyi_partial_solve_wit_7_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (i < n)) (PreH3 : (off > 0)) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (s = (d + (off * sizeof(UINT))))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (l)) = (n + off ))) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (off > 0)) (PreH12 : (n >= 0)) (PreH13 : ((n + off ) <= INT_MAX)) (PreH14 : (s = (d + (off * sizeof(UINT))))) (PreH15 : (((@Zlength Z) (l)) = (n + off ))) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
|--
  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (i < n) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((d + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i d i i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
  **  (UIntArray.seg d 0 i ((@sublist Z) (off) ((off + i )) (l)) )
.

Definition mpn_copyi_partial_solve_wit_8_non_alias :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
  **  (UIntArray.full s n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((s + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i s i 0 n l )
  **  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
.

Definition mpn_copyi_partial_solve_wit_9_non_alias :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full s n l )
  **  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((d + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
  **  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
.

Definition mpn_copyi_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (s: Z) ,
  (mpd_store_Z UINT_MOD s val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full s n l )
) \/
(
forall (val: Z) (n: Z) (s: Z) ,
  (mpd_store_Z UINT_MOD s val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full s n l )
).

Definition mpn_copyi_which_implies_wit_2 :=
(
forall (l: (@list Z)) (d: Z) (n: Z) (s: Z) (i: Z)  (PreH1 : (s = d)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l)) = n)),
  (UIntArray.seg d i n ((@sublist Z) (i) (n) (l)) )
|--
  “ (s = d) ”
  &&  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (l)) )
) \/
(
forall (l: (@list Z)) (d: Z) (n: Z) (s: Z) (i: Z)  (PreH1 : (s = d)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (((@sublist Z) (i) (n) (l)) = ((@app Z) (((@sublist Z) (i) ((i + 1 )) (l))) (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (i) ((i + 1 )) (l)))) = ((i + 1 ) - i )) ”
  &&  emp
).

Definition mpn_copyi_which_implies_wit_2_split_goal_1 :=
forall (l: (@list Z)) (d: Z) (n: Z) (s: Z) (i: Z)  (PreH1 : (s = d)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l)) = n)),
  (((@sublist Z) (i) (n) (l)) = ((@app Z) (((@sublist Z) (i) ((i + 1 )) (l))) (((@sublist Z) ((i + 1 )) (n) (l)))))
.

Definition mpn_copyi_which_implies_wit_2_split_goal_2 :=
forall (l: (@list Z)) (d: Z) (n: Z) (s: Z) (i: Z)  (PreH1 : (s = d)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l)) = n)),
  (((@Zlength Z) (((@sublist Z) (i) ((i + 1 )) (l)))) = ((i + 1 ) - i ))
.

Definition mpn_copyi_which_implies_wit_3 :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (((@Zlength Z) (l)) = (n + off ))),
  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (((@Zlength Z) (l)) = (n + off ))),
  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
).

Definition mpn_copyi_which_implies_wit_3_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (i: Z)  (PreH1 : (s = (d + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (((@Zlength Z) (l)) = (n + off ))),
  (UIntArray.seg d i (n + off ) ((@sublist Z) (i) ((n + off )) (l)) )
|--
  (UIntArray.seg d i (i + 1 ) ((@sublist Z) (i) ((i + 1 )) (l)) )
  **  (UIntArray.seg d (i + 1 ) (off + i ) ((@sublist Z) ((i + 1 )) ((off + i )) (l)) )
  **  (UIntArray.seg s i (i + 1 ) ((@sublist Z) ((off + i )) (((off + i ) + 1 )) (l)) )
  **  (UIntArray.seg d ((off + i ) + 1 ) (n + off ) ((@sublist Z) (((off + i ) + 1 )) ((n + off )) (l)) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_copyi_safety_wit_1_shifted : mpn_copyi_safety_wit_1_shifted.
Axiom proof_of_mpn_copyi_safety_wit_2_off_zero : mpn_copyi_safety_wit_2_off_zero.
Axiom proof_of_mpn_copyi_safety_wit_3_off_pos : mpn_copyi_safety_wit_3_off_pos.
Axiom proof_of_mpn_copyi_safety_wit_4_non_alias : mpn_copyi_safety_wit_4_non_alias.
Axiom proof_of_mpn_copyi_safety_wit_5_off_zero : mpn_copyi_safety_wit_5_off_zero.
Axiom proof_of_mpn_copyi_safety_wit_6_off_zero : mpn_copyi_safety_wit_6_off_zero.
Axiom proof_of_mpn_copyi_safety_wit_7_off_pos : mpn_copyi_safety_wit_7_off_pos.
Axiom proof_of_mpn_copyi_safety_wit_8_off_pos : mpn_copyi_safety_wit_8_off_pos.
Axiom proof_of_mpn_copyi_safety_wit_9_non_alias : mpn_copyi_safety_wit_9_non_alias.
Axiom proof_of_mpn_copyi_safety_wit_10_non_alias : mpn_copyi_safety_wit_10_non_alias.
Axiom proof_of_mpn_copyi_entail_wit_1_off_zero : mpn_copyi_entail_wit_1_off_zero.
Axiom proof_of_mpn_copyi_entail_wit_2_off_pos : mpn_copyi_entail_wit_2_off_pos.
Axiom proof_of_mpn_copyi_entail_wit_3_off_zero : mpn_copyi_entail_wit_3_off_zero.
Axiom proof_of_mpn_copyi_entail_wit_4_off_pos : mpn_copyi_entail_wit_4_off_pos.
Axiom proof_of_mpn_copyi_entail_wit_5_non_alias : mpn_copyi_entail_wit_5_non_alias.
Axiom proof_of_mpn_copyi_entail_wit_6_off_zero : mpn_copyi_entail_wit_6_off_zero.
Axiom proof_of_mpn_copyi_entail_wit_7_off_pos : mpn_copyi_entail_wit_7_off_pos.
Axiom proof_of_mpn_copyi_entail_wit_8_non_alias : mpn_copyi_entail_wit_8_non_alias.
Axiom proof_of_mpn_copyi_return_wit_1_off_zero : mpn_copyi_return_wit_1_off_zero.
Axiom proof_of_mpn_copyi_return_wit_2_off_pos : mpn_copyi_return_wit_2_off_pos.
Axiom proof_of_mpn_copyi_return_wit_3_non_alias : mpn_copyi_return_wit_3_non_alias.
Axiom proof_of_mpn_copyi_partial_solve_wit_1_non_alias : mpn_copyi_partial_solve_wit_1_non_alias.
Axiom proof_of_mpn_copyi_partial_solve_wit_2_off_zero : mpn_copyi_partial_solve_wit_2_off_zero.
Axiom proof_of_mpn_copyi_partial_solve_wit_3_off_pos : mpn_copyi_partial_solve_wit_3_off_pos.
Axiom proof_of_mpn_copyi_partial_solve_wit_4_off_zero : mpn_copyi_partial_solve_wit_4_off_zero.
Axiom proof_of_mpn_copyi_partial_solve_wit_5_off_zero : mpn_copyi_partial_solve_wit_5_off_zero.
Axiom proof_of_mpn_copyi_partial_solve_wit_6_off_pos : mpn_copyi_partial_solve_wit_6_off_pos.
Axiom proof_of_mpn_copyi_partial_solve_wit_7_off_pos : mpn_copyi_partial_solve_wit_7_off_pos.
Axiom proof_of_mpn_copyi_partial_solve_wit_8_non_alias : mpn_copyi_partial_solve_wit_8_non_alias.
Axiom proof_of_mpn_copyi_partial_solve_wit_9_non_alias : mpn_copyi_partial_solve_wit_9_non_alias.
Axiom proof_of_mpn_copyi_which_implies_wit_1 : mpn_copyi_which_implies_wit_1.
Axiom proof_of_mpn_copyi_which_implies_wit_2 : mpn_copyi_which_implies_wit_2.
Axiom proof_of_mpn_copyi_which_implies_wit_3 : mpn_copyi_which_implies_wit_3.

End VC_Correct.
