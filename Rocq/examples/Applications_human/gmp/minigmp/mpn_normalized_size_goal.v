From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_normalized_size.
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
End mpn_normalized_size.
End Specs.

Module FnPtrSpec.
Module mpn_normalized_size.
Definition read0 : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.read0.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.plain.
End mpn_normalized_size.
End FnPtrSpec.

(*----- Function mpn_normalized_size -----*)

Definition mpn_normalized_size_safety_wit_1_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : (normalized_size_read0_guard n_2 l )) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n > 0)),
  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_normalized_size_safety_wit_2_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : (n_2 <= n)) (PreH3 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH6 : (list_within_bound UINT_MOD lp )) (PreH7 : (((@Zlength Z) (lp)) = n)) (PreH8 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_normalized_size_safety_wit_3_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n l )
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_normalized_size_safety_wit_4_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_normalized_size_safety_wit_5_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_normalized_size_safety_wit_6_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_normalized_size_safety_wit_7_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_normalized_size_safety_wit_8_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  (UIntArray.full xp n l )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_normalized_size_safety_wit_9_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  (UIntArray.full xp n l )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_normalized_size_safety_wit_10_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  (UIntArray.full xp n l )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_normalized_size_safety_wit_11_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_normalized_size_safety_wit_12_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_normalized_size_entail_wit_1_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH2 : (list_within_bound UINT_MOD lp )) (PreH3 : (((@Zlength Z) (lp)) = n)) (PreH4 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  (UIntArray.full xp n lp )
|--
  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (lp)) = val) ”
  &&  “ (list_within_bound UINT_MOD lp ) ”
  &&  “ (((@Zlength Z) (lp)) = n) ”
  &&  “ (0 <= n) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  (UIntArray.full xp n lp )
.

Definition mpn_normalized_size_entail_wit_2_read0 :=
forall (val: Z) (xp: Z) (n: Z)  (PreH1 : (n > 0)),
  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (mpd_store_Z UINT_MOD xp val n )
|--
  “ (n <= INT_MAX) ”
  &&  “ (n > 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  (mpd_store_Z UINT_MOD xp val n )
.

Definition mpn_normalized_size_entail_wit_3_read0 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (n > 0)),
  (UIntArray.full xp n l )
|--
  “ (n > 0) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= n) ”
  &&  “ (normalized_size_read0_guard n l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (l)))) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n > 0) ”
  &&  (UIntArray.full xp n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (n > 0)),
  TT && emp 
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (l)))) = val) ”
  &&  “ (normalized_size_read0_guard n l ) ”
  &&  emp
).

Definition mpn_normalized_size_entail_wit_3_read0_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (n > 0)),
  ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (l)))) = val)
.

Definition mpn_normalized_size_entail_wit_3_read0_split_goal_2 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (n > 0)),
  (normalized_size_read0_guard n l )
.

Definition mpn_normalized_size_entail_wit_4_plain :=
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH3 : (list_within_bound UINT_MOD lp )) (PreH4 : (((@Zlength Z) (lp)) = n)) (PreH5 : (0 <= n)),
  (UIntArray.full xp n lp )
|--
  “ (n >= 0) ”
  &&  “ (n <= n) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (lp)))) = val) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (lp)) = val) ”
  &&  “ (list_within_bound UINT_MOD lp ) ”
  &&  “ (((@Zlength Z) (lp)) = n) ”
  &&  “ (0 <= n) ”
  &&  (UIntArray.full xp n ((@sublist Z) (0) (n) (lp)) )
  **  (UIntArray.undef_seg xp n n )
) \/
(
forall (val: Z) (n: Z) (lp: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH3 : (list_within_bound UINT_MOD lp )) (PreH4 : (((@Zlength Z) (lp)) = n)) (PreH5 : (0 <= n)),
  TT && emp 
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (lp)))) = val) ”
  &&  “ (lp = ((@sublist Z) (0) (n) (lp))) ”
  &&  emp
).

Definition mpn_normalized_size_entail_wit_4_plain_split_goal_1 :=
forall (val: Z) (n: Z) (lp: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH3 : (list_within_bound UINT_MOD lp )) (PreH4 : (((@Zlength Z) (lp)) = n)) (PreH5 : (0 <= n)),
  ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (lp)))) = val)
.

Definition mpn_normalized_size_entail_wit_4_plain_split_goal_2 :=
forall (val: Z) (n: Z) (lp: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH3 : (list_within_bound UINT_MOD lp )) (PreH4 : (((@Zlength Z) (lp)) = n)) (PreH5 : (0 <= n)),
  (lp = ((@sublist Z) (0) (n) (lp)))
.

Definition mpn_normalized_size_entail_wit_5_read0 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  (UIntArray.full xp n l )
|--
  “ (n > 0) ”
  &&  “ ((n_2 - 1 ) >= 0) ”
  &&  “ ((n_2 - 1 ) <= n) ”
  &&  “ (normalized_size_read0_guard (n_2 - 1 ) l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (l)))) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n > 0) ”
  &&  (UIntArray.full xp n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  TT && emp 
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (l)))) = val) ”
  &&  “ (normalized_size_read0_guard (n_2 - 1 ) l ) ”
  &&  emp
).

Definition mpn_normalized_size_entail_wit_5_read0_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (l)))) = val)
.

Definition mpn_normalized_size_entail_wit_5_read0_split_goal_2 :=
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  (normalized_size_read0_guard (n_2 - 1 ) l )
.

Definition mpn_normalized_size_entail_wit_6_plain :=
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ ((n_2 - 1 ) >= 0) ”
  &&  “ ((n_2 - 1 ) <= n) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (lp)))) = val) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (lp)) = val) ”
  &&  “ (list_within_bound UINT_MOD lp ) ”
  &&  “ (((@Zlength Z) (lp)) = n) ”
  &&  “ (0 <= n) ”
  &&  (UIntArray.full xp (n_2 - 1 ) ((@sublist Z) (0) ((n_2 - 1 )) (lp)) )
  **  (UIntArray.undef_seg xp (n_2 - 1 ) n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (lp)))) = val) ”
  &&  (UIntArray.full xp (n_2 - 1 ) ((@sublist Z) (0) ((n_2 - 1 )) (lp)) )
  **  (UIntArray.undef_seg xp (n_2 - 1 ) n )
).

Definition mpn_normalized_size_entail_wit_6_plain_split_goal_1 :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (lp)))) = val) ”
.

Definition mpn_normalized_size_entail_wit_6_plain_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  (UIntArray.full xp (n_2 - 1 ) ((@sublist Z) (0) ((n_2 - 1 )) (lp)) )
  **  (UIntArray.undef_seg xp (n_2 - 1 ) n )
.

Definition mpn_normalized_size_entail_wit_7_1_read0 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  (UIntArray.full xp n l )
|--
  “ (n > 0) ”
  &&  “ (n_2 >= 0) ”
  &&  “ (n_2 <= n) ”
  &&  “ (normalized_size_read0_guard n_2 l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1) ”
  &&  (UIntArray.full xp n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  TT && emp 
|--
  “ ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1) ”
  &&  emp
).

Definition mpn_normalized_size_entail_wit_7_1_read0_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1)
.

Definition mpn_normalized_size_entail_wit_7_2_read0 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  (UIntArray.full xp n l )
|--
  “ (n > 0) ”
  &&  “ (n_2 >= 0) ”
  &&  “ (n_2 <= n) ”
  &&  “ (normalized_size_read0_guard n_2 l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1) ”
  &&  (UIntArray.full xp n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  TT && emp 
|--
  “ ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1) ”
  &&  emp
).

Definition mpn_normalized_size_entail_wit_7_2_read0_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) l 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n > 0)) (PreH4 : (n_2 >= 0)) (PreH5 : (n_2 <= n)) (PreH6 : (normalized_size_read0_guard n_2 l )) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n > 0)),
  ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1)
.

Definition mpn_normalized_size_return_wit_1_plain :=
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ (0 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val n_2 )
  **  (UIntArray.undef_seg xp n_2 n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
).

Definition mpn_normalized_size_return_wit_1_plain_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
.

Definition mpn_normalized_size_return_wit_2_read0 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : (normalized_size_read0_guard n_2 l )) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1)),
  (UIntArray.full xp n l )
|--
  “ (0 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  (mpd_store_Z_compact_read0 xp val n_2 )
  **  (UIntArray.undef_seg xp (Zmax (n_2) (1)) n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : (normalized_size_read0_guard n_2 l )) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1)),
  (UIntArray.full xp n l )
|--
  (mpd_store_Z_compact_read0 xp val n_2 )
  **  (UIntArray.undef_seg xp (Zmax (n_2) (1)) n )
).

Definition mpn_normalized_size_return_wit_2_read0_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : (normalized_size_read0_guard n_2 l )) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((last (((@sublist Z) (0) (n_2) (l))) (1)) >= 1)),
  (UIntArray.full xp n l )
|--
  (mpd_store_Z_compact_read0 xp val n_2 )
  **  (UIntArray.undef_seg xp (Zmax (n_2) (1)) n )
.

Definition mpn_normalized_size_return_wit_3_plain :=
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ (0 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val n_2 )
  **  (UIntArray.undef_seg xp n_2 n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
).

Definition mpn_normalized_size_return_wit_3_plain_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH8 : (list_within_bound UINT_MOD lp )) (PreH9 : (((@Zlength Z) (lp)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
.

Definition mpn_normalized_size_partial_solve_wit_1_plain :=
forall (val: Z) (xp: Z) (n: Z)  (PreH1 : (0 <= n)),
  (mpd_store_Z UINT_MOD xp val n )
|--
  “ (0 <= n) ”
  &&  (mpd_store_Z UINT_MOD xp val n )
.

Definition mpn_normalized_size_partial_solve_wit_2_read0 :=
forall (val: Z) (xp: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n > 0)),
  (mpd_store_Z UINT_MOD xp val n )
|--
  “ (n <= INT_MAX) ”
  &&  “ (n > 0) ”
  &&  (mpd_store_Z UINT_MOD xp val n )
.

Definition mpn_normalized_size_partial_solve_wit_3_plain :=
forall (val: Z) (xp: Z) (n: Z) (lp: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (lp)) = val)) (PreH7 : (list_within_bound UINT_MOD lp )) (PreH8 : (((@Zlength Z) (lp)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ (n_2 > 0) ”
  &&  “ (n_2 >= 0) ”
  &&  “ (n_2 <= n) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (lp)))) = val) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (lp)) = val) ”
  &&  “ (list_within_bound UINT_MOD lp ) ”
  &&  “ (((@Zlength Z) (lp)) = n) ”
  &&  “ (0 <= n) ”
  &&  (((xp + ((n_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (lp)) 0))
  **  (UIntArray.missing_i xp (n_2 - 1 ) 0 n_2 ((@sublist Z) (0) (n_2) (lp)) )
  **  (UIntArray.undef_seg xp n_2 n )
.

Definition mpn_normalized_size_partial_solve_wit_4_read0 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : (normalized_size_read0_guard n_2 l )) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n > 0)),
  (UIntArray.full xp n l )
|--
  “ (n_2 > 0) ”
  &&  “ (n > 0) ”
  &&  “ (n_2 >= 0) ”
  &&  “ (n_2 <= n) ”
  &&  “ (normalized_size_read0_guard n_2 l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n > 0) ”
  &&  (((xp + ((n_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - 1 ) l 0))
  **  (UIntArray.missing_i xp (n_2 - 1 ) 0 n l )
.

Definition mpn_normalized_size_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (xp: Z) ,
  (mpd_store_Z UINT_MOD xp val n )
|--
  EX (lp: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (lp)) = val) ”
  &&  “ (list_within_bound UINT_MOD lp ) ”
  &&  “ (((@Zlength Z) (lp)) = n) ”
  &&  (UIntArray.full xp n lp )
) \/
(
forall (val: Z) (n: Z) (xp: Z) ,
  (mpd_store_Z UINT_MOD xp val n )
|--
  EX (lp: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (lp)) = val) ”
  &&  “ (list_within_bound UINT_MOD lp ) ”
  &&  “ (((@Zlength Z) (lp)) = n) ”
  &&  (UIntArray.full xp n lp )
).

Definition mpn_normalized_size_which_implies_wit_2 :=
(
forall (val: Z) (n: Z) (xp: Z) ,
  (mpd_store_Z UINT_MOD xp val n )
|--
  EX (l: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (UIntArray.full xp n l )
) \/
(
forall (val: Z) (n: Z) (xp: Z) ,
  (mpd_store_Z UINT_MOD xp val n )
|--
  EX (l: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (UIntArray.full xp n l )
).

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_normalized_size_safety_wit_1_read0 : mpn_normalized_size_safety_wit_1_read0.
Axiom proof_of_mpn_normalized_size_safety_wit_2_plain : mpn_normalized_size_safety_wit_2_plain.
Axiom proof_of_mpn_normalized_size_safety_wit_3_read0 : mpn_normalized_size_safety_wit_3_read0.
Axiom proof_of_mpn_normalized_size_safety_wit_4_plain : mpn_normalized_size_safety_wit_4_plain.
Axiom proof_of_mpn_normalized_size_safety_wit_5_plain : mpn_normalized_size_safety_wit_5_plain.
Axiom proof_of_mpn_normalized_size_safety_wit_6_read0 : mpn_normalized_size_safety_wit_6_read0.
Axiom proof_of_mpn_normalized_size_safety_wit_7_plain : mpn_normalized_size_safety_wit_7_plain.
Axiom proof_of_mpn_normalized_size_safety_wit_8_read0 : mpn_normalized_size_safety_wit_8_read0.
Axiom proof_of_mpn_normalized_size_safety_wit_9_read0 : mpn_normalized_size_safety_wit_9_read0.
Axiom proof_of_mpn_normalized_size_safety_wit_10_read0 : mpn_normalized_size_safety_wit_10_read0.
Axiom proof_of_mpn_normalized_size_safety_wit_11_plain : mpn_normalized_size_safety_wit_11_plain.
Axiom proof_of_mpn_normalized_size_safety_wit_12_plain : mpn_normalized_size_safety_wit_12_plain.
Axiom proof_of_mpn_normalized_size_entail_wit_1_plain : mpn_normalized_size_entail_wit_1_plain.
Axiom proof_of_mpn_normalized_size_entail_wit_2_read0 : mpn_normalized_size_entail_wit_2_read0.
Axiom proof_of_mpn_normalized_size_entail_wit_3_read0 : mpn_normalized_size_entail_wit_3_read0.
Axiom proof_of_mpn_normalized_size_entail_wit_4_plain : mpn_normalized_size_entail_wit_4_plain.
Axiom proof_of_mpn_normalized_size_entail_wit_5_read0 : mpn_normalized_size_entail_wit_5_read0.
Axiom proof_of_mpn_normalized_size_entail_wit_6_plain : mpn_normalized_size_entail_wit_6_plain.
Axiom proof_of_mpn_normalized_size_entail_wit_7_1_read0 : mpn_normalized_size_entail_wit_7_1_read0.
Axiom proof_of_mpn_normalized_size_entail_wit_7_2_read0 : mpn_normalized_size_entail_wit_7_2_read0.
Axiom proof_of_mpn_normalized_size_return_wit_1_plain : mpn_normalized_size_return_wit_1_plain.
Axiom proof_of_mpn_normalized_size_return_wit_2_read0 : mpn_normalized_size_return_wit_2_read0.
Axiom proof_of_mpn_normalized_size_return_wit_3_plain : mpn_normalized_size_return_wit_3_plain.
Axiom proof_of_mpn_normalized_size_partial_solve_wit_1_plain : mpn_normalized_size_partial_solve_wit_1_plain.
Axiom proof_of_mpn_normalized_size_partial_solve_wit_2_read0 : mpn_normalized_size_partial_solve_wit_2_read0.
Axiom proof_of_mpn_normalized_size_partial_solve_wit_3_plain : mpn_normalized_size_partial_solve_wit_3_plain.
Axiom proof_of_mpn_normalized_size_partial_solve_wit_4_read0 : mpn_normalized_size_partial_solve_wit_4_read0.
Axiom proof_of_mpn_normalized_size_which_implies_wit_1 : mpn_normalized_size_which_implies_wit_1.
Axiom proof_of_mpn_normalized_size_which_implies_wit_2 : mpn_normalized_size_which_implies_wit_2.

End VC_Correct.
