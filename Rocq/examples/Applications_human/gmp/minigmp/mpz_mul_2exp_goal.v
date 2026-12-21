From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_c_program_spec.
Import mpz_mul_2exp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpn_copyd -----*)

Definition mpn_copyd_safety_wit_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((False \/ (True /\ (off = 0))) \/ (True /\ (off > 0))) ”
.

Definition mpn_copyd_safety_wit_2_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_copyd_safety_wit_3_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyd_safety_wit_4_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_copyd_safety_wit_5_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyd_safety_wit_6_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (d = s)) (PreH3 : (off = 0)) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (d = s)) (PreH10 : (d = s)) (PreH11 : (off = 0)) (PreH12 : (n_2 = (n - 1 ))) (PreH13 : (n >= 0)) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : (list_within_bound UINT_MOD l )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n_3)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_copyd_safety_wit_7_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (off > 0)) (PreH2 : (d = (s + (off * sizeof(UINT))))) (PreH3 : ((-1) <= n_3)) (PreH4 : (n_3 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (k_2 <= (n_3 + 1 ))) (PreH8 : ((n_3 + 1 ) <= k_2)) (PreH9 : (0 <= k_2)) (PreH10 : (k_2 <= n)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (list_within_bound UINT_MOD l )) (PreH13 : (off > 0)) (PreH14 : (d = (s + (off * sizeof(UINT))))) (PreH15 : (n_2 = (n - 1 ))) (PreH16 : (n >= 0)) (PreH17 : ((n + off ) <= INT_MAX)) (PreH18 : (k = n)) (PreH19 : (k <= (n_2 + 1 ))) (PreH20 : ((n_2 + 1 ) <= k)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (list_within_bound UINT_MOD l )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n_3)
  **  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.undef_seg s k_2 (off + k_2 ) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_copyd_safety_wit_8_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (n_3 >= 0)) (PreH3 : (d = s)) (PreH4 : (d = s)) (PreH5 : (off = 0)) (PreH6 : ((-1) <= n_3)) (PreH7 : (n_3 < n)) (PreH8 : (n >= 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = s)) (PreH12 : (d = s)) (PreH13 : (off = 0)) (PreH14 : (n_2 = (n - 1 ))) (PreH15 : (n >= 0)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> s)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n_3)
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  “ ((n_3 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_3 - 1 )) ”
.

Definition mpn_copyd_safety_wit_9_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (n_3 >= 0)) (PreH3 : (d = s)) (PreH4 : (d = s)) (PreH5 : (off = 0)) (PreH6 : ((-1) <= n_3)) (PreH7 : (n_3 < n)) (PreH8 : (n >= 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = s)) (PreH12 : (d = s)) (PreH13 : (off = 0)) (PreH14 : (n_2 = (n - 1 ))) (PreH15 : (n >= 0)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> s)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n_3)
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyd_safety_wit_10_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (d = (s + (off * sizeof(UINT))))) (PreH10 : (off > 0)) (PreH11 : (0 <= n_2)) (PreH12 : (n_2 < n)) (PreH13 : (n >= 0)) (PreH14 : ((n + off ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  (((d + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0))
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_copyd_safety_wit_11_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (d = (s + (off * sizeof(UINT))))) (PreH10 : (off > 0)) (PreH11 : (0 <= n_2)) (PreH12 : (n_2 < n)) (PreH13 : (n >= 0)) (PreH14 : ((n + off ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  (((d + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0))
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyd_entail_wit_1_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
|--
  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  TT && emp 
|--
  “ (d = s) ”
  &&  “ (d = s) ”
  &&  emp
).

Definition mpn_copyd_entail_wit_1_off_zero_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  (d = s)
.

Definition mpn_copyd_entail_wit_1_off_zero_split_goal_2 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off = 0)),
  (d = s)
.

Definition mpn_copyd_entail_wit_2_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
|--
  EX (k: Z) ,
  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (k = n) ”
  &&  “ (k <= ((n - 1 ) + 1 )) ”
  &&  “ (((n - 1 ) + 1 ) <= k) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 k ((@sublist Z) (0) (k) (l)) )
  **  (UIntArray.undef_seg s k (off + k ) )
  **  (UIntArray.seg d k n ((@sublist Z) (k) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  TT && emp 
|--
  “ (((@sublist Z) (n) (n) (l)) = (@nil Z)) ”
  &&  emp
).

Definition mpn_copyd_entail_wit_2_off_pos_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (off > 0)),
  (((@sublist Z) (n) (n) (l)) = (@nil Z))
.

Definition mpn_copyd_entail_wit_3_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = s)) (PreH2 : (d = s)) (PreH3 : (off = 0)) (PreH4 : (n_2 = (n - 1 ))) (PreH5 : (n >= 0)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ (n_2 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
.

Definition mpn_copyd_entail_wit_4_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z)  (PreH1 : (off > 0)) (PreH2 : (d = (s + (off * sizeof(UINT))))) (PreH3 : (n_2 = (n - 1 ))) (PreH4 : (n >= 0)) (PreH5 : ((n + off ) <= INT_MAX)) (PreH6 : (k = n)) (PreH7 : (k <= (n_2 + 1 ))) (PreH8 : ((n_2 + 1 ) <= k)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k ((@sublist Z) (0) (k) (l)) )
  **  (UIntArray.undef_seg s k (off + k ) )
  **  (UIntArray.seg d k n ((@sublist Z) (k) (n) (l)) )
|--
  EX (k_2: Z) ,
  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (k_2 <= (n_2 + 1 )) ”
  &&  “ ((n_2 + 1 ) <= k_2) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (n_2 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (k = n) ”
  &&  “ (k <= (n_2 + 1 )) ”
  &&  “ ((n_2 + 1 ) <= k) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.undef_seg s k_2 (off + k_2 ) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
.

Definition mpn_copyd_entail_wit_5_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (n_3 >= 0)) (PreH2 : (off > 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (k_2 <= (n_3 + 1 ))) (PreH9 : ((n_3 + 1 ) <= k_2)) (PreH10 : (0 <= k_2)) (PreH11 : (k_2 <= n)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (off > 0)) (PreH15 : (d = (s + (off * sizeof(UINT))))) (PreH16 : (n_2 = (n - 1 ))) (PreH17 : (n >= 0)) (PreH18 : ((n + off ) <= INT_MAX)) (PreH19 : (k = n)) (PreH20 : (k <= (n_2 + 1 ))) (PreH21 : ((n_2 + 1 ) <= k)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.undef_seg s k_2 (off + k_2 ) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_3) ”
  &&  “ (n_3 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 (n_3 + 1 ) ((@sublist Z) (0) ((n_3 + 1 )) (l)) )
  **  (UIntArray.undef_seg s (n_3 + 1 ) ((off + n_3 ) + 1 ) )
  **  (UIntArray.seg d (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (n_3 >= 0)) (PreH2 : (off > 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (k_2 <= (n_3 + 1 ))) (PreH9 : ((n_3 + 1 ) <= k_2)) (PreH10 : (0 <= k_2)) (PreH11 : (k_2 <= n)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (off > 0)) (PreH15 : (d = (s + (off * sizeof(UINT))))) (PreH16 : (n_2 = (n - 1 ))) (PreH17 : (n >= 0)) (PreH18 : ((n + off ) <= INT_MAX)) (PreH19 : (k = n)) (PreH20 : (k <= (n_2 + 1 ))) (PreH21 : ((n_2 + 1 ) <= k)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  (UIntArray.seg s 0 (n_3 + 1 ) ((@sublist Z) (0) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg d (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
).

Definition mpn_copyd_entail_wit_5_off_pos_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (n_3 >= 0)) (PreH2 : (off > 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (k_2 <= (n_3 + 1 ))) (PreH9 : ((n_3 + 1 ) <= k_2)) (PreH10 : (0 <= k_2)) (PreH11 : (k_2 <= n)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (off > 0)) (PreH15 : (d = (s + (off * sizeof(UINT))))) (PreH16 : (n_2 = (n - 1 ))) (PreH17 : (n >= 0)) (PreH18 : ((n + off ) <= INT_MAX)) (PreH19 : (k = n)) (PreH20 : (k <= (n_2 + 1 ))) (PreH21 : ((n_2 + 1 ) <= k)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  (UIntArray.seg s 0 (n_3 + 1 ) ((@sublist Z) (0) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg d (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
.

Definition mpn_copyd_entail_wit_6_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (n_3 >= 0)) (PreH3 : (d = s)) (PreH4 : (d = s)) (PreH5 : (off = 0)) (PreH6 : ((-1) <= n_3)) (PreH7 : (n_3 < n)) (PreH8 : (n >= 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = s)) (PreH12 : (d = s)) (PreH13 : (off = 0)) (PreH14 : (n_2 = (n - 1 ))) (PreH15 : (n >= 0)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  ((( &( "d" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ ((-1) <= (n_3 - 1 )) ”
  &&  “ ((n_3 - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ (n_2 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "d" ) )) # Ptr  |-> d)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (n_3 >= 0)) (PreH3 : (d = s)) (PreH4 : (d = s)) (PreH5 : (off = 0)) (PreH6 : ((-1) <= n_3)) (PreH7 : (n_3 < n)) (PreH8 : (n >= 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = s)) (PreH12 : (d = s)) (PreH13 : (off = 0)) (PreH14 : (n_2 = (n - 1 ))) (PreH15 : (n >= 0)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
).

Definition mpn_copyd_entail_wit_6_off_zero_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (n_3 >= 0)) (PreH3 : (d = s)) (PreH4 : (d = s)) (PreH5 : (off = 0)) (PreH6 : ((-1) <= n_3)) (PreH7 : (n_3 < n)) (PreH8 : (n >= 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = s)) (PreH12 : (d = s)) (PreH13 : (off = 0)) (PreH14 : (n_2 = (n - 1 ))) (PreH15 : (n >= 0)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
.

Definition mpn_copyd_entail_wit_7_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (d = (s + (off * sizeof(UINT))))) (PreH10 : (off > 0)) (PreH11 : (0 <= n_2)) (PreH12 : (n_2 < n)) (PreH13 : (n >= 0)) (PreH14 : ((n + off ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  (((d + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0))
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  EX (k: Z)  (n_3: Z)  (k_2: Z) ,
  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ ((-1) <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (k_2 <= ((n_2 - 1 ) + 1 )) ”
  &&  “ (((n_2 - 1 ) + 1 ) <= k_2) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (n_3 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (k = n) ”
  &&  “ (k <= (n_3 + 1 )) ”
  &&  “ ((n_3 + 1 ) <= k) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.undef_seg s k_2 (off + k_2 ) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : ((Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0) <= UINT_MAX)) (PreH2 : ((Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0) >= 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : (off > 0)) (PreH5 : (0 <= n_2)) (PreH6 : (n_2 < n)) (PreH7 : (n >= 0)) (PreH8 : ((n + off ) <= INT_MAX)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = (s + (off * sizeof(UINT))))) (PreH12 : (off > 0)) (PreH13 : (0 <= n_2)) (PreH14 : (n_2 < n)) (PreH15 : (n >= 0)) (PreH16 : ((n + off ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (l)) = n)) (PreH18 : (list_within_bound UINT_MOD l )),
  (((d + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0))
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  EX (k: Z) ,
  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ ((-1) <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (k <= ((n_2 - 1 ) + 1 )) ”
  &&  “ (((n_2 - 1 ) + 1 ) <= k) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (off > 0) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (n <= ((n - 1 ) + 1 )) ”
  &&  “ (((n - 1 ) + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 k ((@sublist Z) (0) (k) (l)) )
  **  (UIntArray.undef_seg s k (off + k ) )
  **  (UIntArray.seg d k n ((@sublist Z) (k) (n) (l)) )
).

Definition mpn_copyd_return_wit_1_off_zero :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (n_3 < 0)) (PreH2 : (d = s)) (PreH3 : (d = s)) (PreH4 : (off = 0)) (PreH5 : ((-1) <= n_3)) (PreH6 : (n_3 < n)) (PreH7 : (n >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (d = s)) (PreH11 : (d = s)) (PreH12 : (off = 0)) (PreH13 : (n_2 = (n - 1 ))) (PreH14 : (n >= 0)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  (UIntArray.undef_seg s 0 off )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (n_3 < 0)) (PreH2 : (d = s)) (PreH3 : (d = s)) (PreH4 : (off = 0)) (PreH5 : ((-1) <= n_3)) (PreH6 : (n_3 < n)) (PreH7 : (n >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (d = s)) (PreH11 : (d = s)) (PreH12 : (off = 0)) (PreH13 : (n_2 = (n - 1 ))) (PreH14 : (n >= 0)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  (UIntArray.undef_seg s 0 off )
).

Definition mpn_copyd_return_wit_1_off_zero_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (n_3 < 0)) (PreH2 : (d = s)) (PreH3 : (d = s)) (PreH4 : (off = 0)) (PreH5 : ((-1) <= n_3)) (PreH6 : (n_3 < n)) (PreH7 : (n >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (d = s)) (PreH11 : (d = s)) (PreH12 : (off = 0)) (PreH13 : (n_2 = (n - 1 ))) (PreH14 : (n >= 0)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  (UIntArray.undef_seg s 0 off )
.

Definition mpn_copyd_return_wit_2_off_pos :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (n_3 < 0)) (PreH2 : (off > 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (k_2 <= (n_3 + 1 ))) (PreH9 : ((n_3 + 1 ) <= k_2)) (PreH10 : (0 <= k_2)) (PreH11 : (k_2 <= n)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (off > 0)) (PreH15 : (d = (s + (off * sizeof(UINT))))) (PreH16 : (n_2 = (n - 1 ))) (PreH17 : (n >= 0)) (PreH18 : ((n + off ) <= INT_MAX)) (PreH19 : (k = n)) (PreH20 : (k <= (n_2 + 1 ))) (PreH21 : ((n_2 + 1 ) <= k)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.undef_seg s k_2 (off + k_2 ) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  (UIntArray.undef_seg s 0 off )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (n_3 < 0)) (PreH2 : (off > 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (k_2 <= (n_3 + 1 ))) (PreH9 : ((n_3 + 1 ) <= k_2)) (PreH10 : (0 <= k_2)) (PreH11 : (k_2 <= n)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (off > 0)) (PreH15 : (d = (s + (off * sizeof(UINT))))) (PreH16 : (n_2 = (n - 1 ))) (PreH17 : (n >= 0)) (PreH18 : ((n + off ) <= INT_MAX)) (PreH19 : (k = n)) (PreH20 : (k <= (n_2 + 1 ))) (PreH21 : ((n_2 + 1 ) <= k)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
).

Definition mpn_copyd_return_wit_2_off_pos_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (k: Z) (n_2: Z) (k_2: Z) (n_3: Z)  (PreH1 : (n_3 < 0)) (PreH2 : (off > 0)) (PreH3 : (d = (s + (off * sizeof(UINT))))) (PreH4 : ((-1) <= n_3)) (PreH5 : (n_3 < n)) (PreH6 : (n >= 0)) (PreH7 : ((n + off ) <= INT_MAX)) (PreH8 : (k_2 <= (n_3 + 1 ))) (PreH9 : ((n_3 + 1 ) <= k_2)) (PreH10 : (0 <= k_2)) (PreH11 : (k_2 <= n)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : (list_within_bound UINT_MOD l )) (PreH14 : (off > 0)) (PreH15 : (d = (s + (off * sizeof(UINT))))) (PreH16 : (n_2 = (n - 1 ))) (PreH17 : (n >= 0)) (PreH18 : ((n + off ) <= INT_MAX)) (PreH19 : (k = n)) (PreH20 : (k <= (n_2 + 1 ))) (PreH21 : ((n_2 + 1 ) <= k)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 k_2 ((@sublist Z) (0) (k_2) (l)) )
  **  (UIntArray.seg d k_2 n ((@sublist Z) (k_2) (n) (l)) )
|--
  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )
.

Definition mpn_copyd_partial_solve_wit_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (off >= 0)) (PreH3 : ((n + off ) <= INT_MAX)) (PreH4 : (d = (s + (off * sizeof(UINT))))) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full s n l )
  **  (UIntArray.undef_seg s n (n + off ) )
|--
  “ (n >= 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full s n l )
  **  (UIntArray.undef_seg s n (n + off ) )
.

Definition mpn_copyd_partial_solve_wit_2_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (n_3 >= 0)) (PreH2 : (d = s)) (PreH3 : (d = s)) (PreH4 : (off = 0)) (PreH5 : ((-1) <= n_3)) (PreH6 : (n_3 < n)) (PreH7 : (n >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (d = s)) (PreH11 : (d = s)) (PreH12 : (off = 0)) (PreH13 : (n_2 = (n - 1 ))) (PreH14 : (n >= 0)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (s = s) ”
  &&  “ (d = s) ”
  &&  “ (0 <= n_3) ”
  &&  “ (n_3 < n) ”
  &&  “ (n_3 >= 0) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ ((-1) <= n_3) ”
  &&  “ (n_3 < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ (n_2 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "d" ) )) # Ptr  |-> s)
  **  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
.

Definition mpn_copyd_partial_solve_wit_3_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 (n_2 + 1 ) ((@sublist Z) (0) ((n_2 + 1 )) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 (n_2 + 1 ) ((@sublist Z) (0) ((n_2 + 1 )) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
.

Definition mpn_copyd_partial_solve_wit_4_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (s = s)) (PreH2 : (d = s)) (PreH3 : (n_3 >= 0)) (PreH4 : (d = s)) (PreH5 : (d = s)) (PreH6 : (off = 0)) (PreH7 : ((-1) <= n_3)) (PreH8 : (n_3 < n)) (PreH9 : (n >= 0)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (d = s)) (PreH13 : (d = s)) (PreH14 : (off = 0)) (PreH15 : (n_2 = (n - 1 ))) (PreH16 : (n >= 0)) (PreH17 : (((@Zlength Z) (l)) = n)) (PreH18 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  “ (d = s) ”
  &&  “ (n_3 >= 0) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ ((-1) <= n_3) ”
  &&  “ (n_3 < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ (n_2 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((s + (n_3 * sizeof(UINT)))) # UInt  |-> (Znth (n_3 - n_3 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) 0))
  **  (UIntArray.missing_i s n_3 n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
.

Definition mpn_copyd_partial_solve_wit_5_off_zero :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z) (n_3: Z)  (PreH1 : (d = s)) (PreH2 : (n_3 >= 0)) (PreH3 : (d = s)) (PreH4 : (d = s)) (PreH5 : (off = 0)) (PreH6 : ((-1) <= n_3)) (PreH7 : (n_3 < n)) (PreH8 : (n >= 0)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (d = s)) (PreH12 : (d = s)) (PreH13 : (off = 0)) (PreH14 : (n_2 = (n - 1 ))) (PreH15 : (n >= 0)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
|--
  “ (d = s) ”
  &&  “ (n_3 >= 0) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ ((-1) <= n_3) ”
  &&  “ (n_3 < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = s) ”
  &&  “ (d = s) ”
  &&  “ (off = 0) ”
  &&  “ (n_2 = (n - 1 )) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((s + (n_3 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i s n_3 n_3 (n_3 + 1 ) ((@sublist Z) (n_3) ((n_3 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_3 ((@sublist Z) (0) (n_3) (l)) )
  **  (UIntArray.seg s (n_3 + 1 ) n ((@sublist Z) ((n_3 + 1 )) (n) (l)) )
.

Definition mpn_copyd_partial_solve_wit_6_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (d = (s + (off * sizeof(UINT))))) (PreH10 : (off > 0)) (PreH11 : (0 <= n_2)) (PreH12 : (n_2 < n)) (PreH13 : (n >= 0)) (PreH14 : ((n + off ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.undef_seg d n_2 (n_2 + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((s + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - n_2 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) 0))
  **  (UIntArray.missing_i s n_2 n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.undef_seg d n_2 (n_2 + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
.

Definition mpn_copyd_partial_solve_wit_7_off_pos :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (d = (s + (off * sizeof(UINT))))) (PreH10 : (off > 0)) (PreH11 : (0 <= n_2)) (PreH12 : (n_2 < n)) (PreH13 : (n >= 0)) (PreH14 : ((n + off ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = n)) (PreH16 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.undef_seg d n_2 (n_2 + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((d + (n_2 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
.

Definition mpn_copyd_which_implies_wit_1 :=
(
forall (l: (@list Z)) (off: Z) (n: Z) (s: Z) ,
  (UIntArray.full s n l )
  **  (UIntArray.undef_seg s n (n + off ) )
|--
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg s n (n + off ) )
) \/
(
forall (l: (@list Z)) (n: Z) (s: Z) ,
  (UIntArray.full s n l )
|--
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
).

Definition mpn_copyd_which_implies_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (n: Z) (s: Z) ,
  (UIntArray.full s n l )
|--
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
.

Definition mpn_copyd_which_implies_wit_2 :=
(
forall (l: (@list Z)) (d: Z) (s: Z) (n: Z) (d_2: Z) (n_2: Z)  (PreH1 : (d_2 = s)) (PreH2 : (d = s)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  “ (d_2 = s) ”
  &&  “ (d = s) ”
  &&  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
) \/
(
forall (l: (@list Z)) (d: Z) (s: Z) (n: Z) (d_2: Z) (n_2: Z)  (PreH1 : (d_2 = s)) (PreH2 : (d = s)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
).

Definition mpn_copyd_which_implies_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (d: Z) (s: Z) (n: Z) (d_2: Z) (n_2: Z)  (PreH1 : (d_2 = s)) (PreH2 : (d = s)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)),
  (UIntArray.seg s 0 n ((@sublist Z) (0) (n) (l)) )
|--
  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.seg s (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
.

Definition mpn_copyd_which_implies_wit_3 :=
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg s 0 (n_2 + 1 ) ((@sublist Z) (0) ((n_2 + 1 )) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
|--
  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (off > 0) ”
  &&  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.seg s 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.seg s n_2 (n_2 + 1 ) ((@sublist Z) (n_2) ((n_2 + 1 )) (l)) )
  **  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.undef_seg d n_2 (n_2 + 1 ) )
  **  (UIntArray.seg d (n_2 + 1 ) n ((@sublist Z) ((n_2 + 1 )) (n) (l)) )
) \/
(
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
|--
  “ (((@sublist Z) (0) ((n_2 + 1 )) (l)) = ((@app Z) (((@sublist Z) (0) (n_2) (l))) (((@sublist Z) (n_2) ((n_2 + 1 )) (l))))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (0) (n_2) (l)))) = (n_2 - 0 )) ”
  &&  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.undef_seg d n_2 (n_2 + 1 ) )
).

Definition mpn_copyd_which_implies_wit_3_split_goal_1 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
|--
  “ (((@sublist Z) (0) ((n_2 + 1 )) (l)) = ((@app Z) (((@sublist Z) (0) (n_2) (l))) (((@sublist Z) (n_2) ((n_2 + 1 )) (l))))) ”
.

Definition mpn_copyd_which_implies_wit_3_split_goal_2 :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (n_2) (l)))) = (n_2 - 0 )) ”
.

Definition mpn_copyd_which_implies_wit_3_split_goal_spatial :=
forall (l: (@list Z)) (off: Z) (d: Z) (s: Z) (n: Z) (n_2: Z)  (PreH1 : (d = (s + (off * sizeof(UINT))))) (PreH2 : (off > 0)) (PreH3 : (0 <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (n >= 0)) (PreH6 : ((n + off ) <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )),
  (UIntArray.undef_seg s (n_2 + 1 ) ((off + n_2 ) + 1 ) )
|--
  (UIntArray.undef_seg s (n_2 + 1 ) (off + n_2 ) )
  **  (UIntArray.undef_seg d n_2 (n_2 + 1 ) )
.

(*----- Function mpn_zero -----*)

Definition mpn_zero_safety_wit_1 :=
forall (rp: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_zero_safety_wit_2 :=
forall (rp: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= INT_MAX)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_zero_safety_wit_3 :=
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : ((-1) <= n_2)) (PreH2 : (n_2 < n)) (PreH3 : (n >= 0)) (PreH4 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH5 : (list_within_bound UINT_MOD l_done )) (PreH6 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg rp 0 (n_2 + 1 ) )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_zero_safety_wit_4 :=
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.undef_seg rp n_2 (n_2 + 1 ) )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_zero_safety_wit_5 :=
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (((rp + (n_2 * sizeof(UINT)))) # UInt  |-> 0)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_zero_safety_wit_6 :=
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (((rp + (n_2 * sizeof(UINT)))) # UInt  |-> 0)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_zero_entail_wit_1 :=
(
forall (rp: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= INT_MAX)),
  (UIntArray.undef_seg rp 0 n )
|--
  EX (l_done: (@list Z)) ,
  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = 0) ”
  &&  (UIntArray.undef_seg rp 0 ((n - 1 ) + 1 ) )
  **  (UIntArray.seg rp ((n - 1 ) + 1 ) n l_done )
) \/
(
forall (rp: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= INT_MAX)),
  TT && emp 
|--
  EX (l_done: (@list Z)) ,
  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - ((n - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = 0) ”
  &&  (UIntArray.seg rp ((n - 1 ) + 1 ) n l_done )
).

Definition mpn_zero_entail_wit_2 :=
(
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (((rp + (n_2 * sizeof(UINT)))) # UInt  |-> 0)
  **  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ ((-1) <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - ((n_2 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = 0) ”
  &&  (UIntArray.undef_seg rp 0 ((n_2 - 1 ) + 1 ) )
  **  (UIntArray.seg rp ((n_2 - 1 ) + 1 ) n l_done_2 )
) \/
(
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (0 <= UINT_MAX)) (PreH2 : (0 >= 0)) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (n >= 0)) (PreH7 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH8 : (list_within_bound UINT_MOD l_done )) (PreH9 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (((rp + (n_2 * sizeof(UINT)))) # UInt  |-> 0)
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  EX (l_done_2: (@list Z)) ,
  “ ((-1) <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (n - ((n_2 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = 0) ”
  &&  (UIntArray.seg rp ((n_2 - 1 ) + 1 ) n l_done_2 )
).

Definition mpn_zero_return_wit_1 :=
(
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (UIntArray.undef_seg rp 0 (n_2 + 1 ) )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  (UIntArray.full rp n l )
) \/
(
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  (UIntArray.full rp n l )
).

Definition mpn_zero_partial_solve_wit_1 :=
forall (rp: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= INT_MAX)),
  (UIntArray.undef_seg rp 0 n )
|--
  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  (UIntArray.undef_seg rp 0 n )
.

Definition mpn_zero_partial_solve_wit_2 :=
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (UIntArray.undef_seg rp 0 (n_2 + 1 ) )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  “ (0 <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = 0) ”
  &&  (UIntArray.undef_seg rp 0 (n_2 + 1 ) )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
.

Definition mpn_zero_partial_solve_wit_3 :=
forall (rp: Z) (n: Z) (l_done: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (n >= 0)) (PreH5 : (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) ))) (PreH6 : (list_within_bound UINT_MOD l_done )) (PreH7 : ((list_to_Z (UINT_MOD) (l_done)) = 0)),
  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.undef_seg rp n_2 (n_2 + 1 ) )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
|--
  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (n >= 0) ”
  &&  “ (((@Zlength Z) (l_done)) = (n - (n_2 + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = 0) ”
  &&  (((rp + (n_2 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.seg rp (n_2 + 1 ) n l_done )
.

Definition mpn_zero_which_implies_wit_1 :=
forall (n: Z) (rp: Z) ,
  (UIntArray.undef_seg rp 0 n )
|--
  (UIntArray.undef_seg rp 0 n )
.

Definition mpn_zero_which_implies_wit_2 :=
forall (rp: Z) (n: Z) (n_2: Z)  (PreH1 : (0 <= n_2)) (PreH2 : (n_2 < n)),
  (UIntArray.undef_seg rp 0 (n_2 + 1 ) )
|--
  (UIntArray.undef_seg rp 0 n_2 )
  **  (UIntArray.undef_seg rp n_2 (n_2 + 1 ) )
.

(*----- Function mpz_mul_2exp -----*)

Definition mpz_mul_2exp_safety_wit_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_3 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <> 0) ”
.

Definition mpz_mul_2exp_safety_wit_4 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_mul_2exp_safety_wit_5 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <> 0) ”
.

Definition mpz_mul_2exp_safety_wit_6 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_mul_2exp_safety_wit_7 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) ”
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) ”
).

Definition mpz_mul_2exp_safety_wit_7_split_goal_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
.

Definition mpz_mul_2exp_safety_wit_7_split_goal_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((INT_MIN) <= ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) ”
.

Definition mpz_mul_2exp_safety_wit_8 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) ”
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) ”
).

Definition mpz_mul_2exp_safety_wit_8_split_goal_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
.

Definition mpz_mul_2exp_safety_wit_8_split_goal_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((INT_MIN) <= ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) ”
.

Definition mpz_mul_2exp_safety_wit_9 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) )) ”
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) )) ”
).

Definition mpz_mul_2exp_safety_wit_9_split_goal_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
.

Definition mpz_mul_2exp_safety_wit_9_split_goal_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((INT_MIN) <= (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) )) ”
.

Definition mpz_mul_2exp_safety_wit_10 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_11 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign z size )) (PreH2 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)))) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_12 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign z size )) (PreH2 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)))) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_13 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (same_sign z size )) (PreH3 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)))) (PreH4 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (r = u)) (PreH8 : (bits >= 0)) (PreH9 : (mpz_mul_2exp_fits z bits )) (PreH10 : (same_sign z size )) (PreH11 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |-> retval_2)
|--
  “ False ”
.

Definition mpz_mul_2exp_safety_wit_14 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (same_sign z size )) (PreH3 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)))) (PreH4 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (r = u)) (PreH8 : (bits >= 0)) (PreH9 : (mpz_mul_2exp_fits z bits )) (PreH10 : (same_sign z size )) (PreH11 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |-> retval_2)
|--
  “ False ”
.

Definition mpz_mul_2exp_safety_wit_15 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift > 0)) (PreH12 : (1 <= shift)) (PreH13 : (shift < 32)) (PreH14 : (rn = ((un + limbs ) + 1 ))) (PreH15 : (rn <= INT_MAX)) (PreH16 : ((un + limbs ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_in)) = un)) (PreH18 : (list_within_bound UINT_MOD l_in )) (PreH19 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH20 : ((last (l_in) (1)) >= 1)) (PreH21 : (((@Zlength Z) (l_out)) = un)) (PreH22 : (list_within_bound UINT_MOD l_out )) (PreH23 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH24 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH25 : (u__mp_d = rp)) (PreH26 : (rp = u__mp_d)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((( &( "cy" ) )) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp (un + limbs ) rn )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ ((rn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rn - 1 )) ”
.

Definition mpz_mul_2exp_safety_wit_16 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift > 0)) (PreH12 : (1 <= shift)) (PreH13 : (shift < 32)) (PreH14 : (rn = ((un + limbs ) + 1 ))) (PreH15 : (rn <= INT_MAX)) (PreH16 : ((un + limbs ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_in)) = un)) (PreH18 : (list_within_bound UINT_MOD l_in )) (PreH19 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH20 : ((last (l_in) (1)) >= 1)) (PreH21 : (((@Zlength Z) (l_out)) = un)) (PreH22 : (list_within_bound UINT_MOD l_out )) (PreH23 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH24 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH25 : (u__mp_d = rp)) (PreH26 : (rp = u__mp_d)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((( &( "cy" ) )) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp (un + limbs ) rn )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_mul_2exp_safety_wit_17 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (cy_val = 0)) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (un = (Zabs (size)))) (PreH8 : (un > 0)) (PreH9 : (limbs = (bits ÷ 32 ))) (PreH10 : (limbs >= 0)) (PreH11 : (shift = (bits % ( 32 ) ))) (PreH12 : (shift > 0)) (PreH13 : (1 <= shift)) (PreH14 : (shift < 32)) (PreH15 : (rn = ((un + limbs ) + 1 ))) (PreH16 : (rn <= INT_MAX)) (PreH17 : ((un + limbs ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_in)) = un)) (PreH19 : (list_within_bound UINT_MOD l_in )) (PreH20 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH21 : ((last (l_in) (1)) >= 1)) (PreH22 : (((@Zlength Z) (l_out)) = un)) (PreH23 : (list_within_bound UINT_MOD l_out )) (PreH24 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH25 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH26 : (u__mp_d = rp)) (PreH27 : (rp = u__mp_d)),
  (UIntArray.undef_seg rp ((un + limbs ) + 1 ) rn )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((( &( "cy" ) )) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ ((rn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rn - 1 )) ”
.

Definition mpz_mul_2exp_safety_wit_18 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (cy_val <> 0)) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (un = (Zabs (size)))) (PreH8 : (un > 0)) (PreH9 : (limbs = (bits ÷ 32 ))) (PreH10 : (limbs >= 0)) (PreH11 : (shift = (bits % ( 32 ) ))) (PreH12 : (shift > 0)) (PreH13 : (1 <= shift)) (PreH14 : (shift < 32)) (PreH15 : (rn = ((un + limbs ) + 1 ))) (PreH16 : (rn <= INT_MAX)) (PreH17 : ((un + limbs ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_in)) = un)) (PreH19 : (list_within_bound UINT_MOD l_in )) (PreH20 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH21 : ((last (l_in) (1)) >= 1)) (PreH22 : (((@Zlength Z) (l_out)) = un)) (PreH23 : (list_within_bound UINT_MOD l_out )) (PreH24 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH25 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH26 : (u__mp_d = rp)) (PreH27 : (rp = u__mp_d)),
  (UIntArray.undef_seg rp ((un + limbs ) + 1 ) rn )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((( &( "cy" ) )) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ ((rn - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rn - 0 )) ”
.

Definition mpz_mul_2exp_safety_wit_19 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift > 0)) (PreH12 : (1 <= shift)) (PreH13 : (shift < 32)) (PreH14 : (rn = ((un + limbs ) + 1 ))) (PreH15 : (rn <= INT_MAX)) (PreH16 : ((un + limbs ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_in)) = un)) (PreH18 : (list_within_bound UINT_MOD l_in )) (PreH19 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH20 : ((last (l_in) (1)) >= 1)) (PreH21 : (((@Zlength Z) (l_out)) = un)) (PreH22 : (list_within_bound UINT_MOD l_out )) (PreH23 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH24 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH25 : (u__mp_d = rp)) (PreH26 : (rp = u__mp_d)),
  (UIntArray.undef_seg rp ((un + limbs ) + 1 ) rn )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((( &( "cy" ) )) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_20 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val <> 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> (rn - 0 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ ((rn - 0 ) <> (INT_MIN)) ”
.

Definition mpz_mul_2exp_safety_wit_21 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = limbs)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH4 : (cy_val <> 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift > 0)) (PreH16 : (1 <= shift)) (PreH17 : (shift < 32)) (PreH18 : (rn = ((un + limbs ) + 1 ))) (PreH19 : (rn <= INT_MAX)) (PreH20 : ((un + limbs ) <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_in)) = un)) (PreH22 : (list_within_bound UINT_MOD l_in )) (PreH23 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH24 : ((last (l_in) (1)) >= 1)) (PreH25 : (((@Zlength Z) (l_out)) = un)) (PreH26 : (list_within_bound UINT_MOD l_out )) (PreH27 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH28 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH29 : (u__mp_d = rp)) (PreH30 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> (rn - 0 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_22 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val = 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> (rn - 1 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ ((rn - 1 ) <> (INT_MIN)) ”
.

Definition mpz_mul_2exp_safety_wit_23 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = limbs)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH4 : (cy_val = 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift > 0)) (PreH16 : (1 <= shift)) (PreH17 : (shift < 32)) (PreH18 : (rn = ((un + limbs ) + 1 ))) (PreH19 : (rn <= INT_MAX)) (PreH20 : ((un + limbs ) <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_in)) = un)) (PreH22 : (list_within_bound UINT_MOD l_in )) (PreH23 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH24 : ((last (l_in) (1)) >= 1)) (PreH25 : (((@Zlength Z) (l_out)) = un)) (PreH26 : (list_within_bound UINT_MOD l_out )) (PreH27 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH28 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH29 : (u__mp_d = rp)) (PreH30 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> (rn - 1 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_safety_wit_24 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l_2)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l_2 )) (PreH4 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift = 0)) (PreH16 : (rn = (un + limbs ))) (PreH17 : (rn <= INT_MAX)) (PreH18 : ((un + limbs ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (l)) = un)) (PreH20 : (list_within_bound UINT_MOD l )) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH24 : (u__mp_d = rp)) (PreH25 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l_2 )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (rn <> (INT_MIN)) ”
.

Definition mpz_mul_2exp_safety_wit_25 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (((@Zlength Z) (l_2)) = limbs)) (PreH2 : (list_within_bound UINT_MOD l_2 )) (PreH3 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (un = (Zabs (size)))) (PreH10 : (un > 0)) (PreH11 : (limbs = (bits ÷ 32 ))) (PreH12 : (limbs >= 0)) (PreH13 : (shift = (bits % ( 32 ) ))) (PreH14 : (shift = 0)) (PreH15 : (rn = (un + limbs ))) (PreH16 : (rn <= INT_MAX)) (PreH17 : ((un + limbs ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (l)) = un)) (PreH19 : (list_within_bound UINT_MOD l )) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : ((last (l) (1)) >= 1)) (PreH22 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH23 : (u__mp_d = rp)) (PreH24 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l_2 )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "limbs" ) )) # Int  |-> limbs)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "rn" ) )) # Int  |-> rn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_mul_2exp_entail_wit_1 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )),
  (store_Z r z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )),
  (store_Z r z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
).

Definition mpz_mul_2exp_entail_wit_2 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (same_sign z size )) (PreH3 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)))) (PreH4 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (r = u)) (PreH8 : (bits >= 0)) (PreH9 : (mpz_mul_2exp_fits z bits )) (PreH10 : (same_sign z size )) (PreH11 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (size_2: Z)  (cap_2: Z)  (u__mp_alloc: Z)  (u__mp_d: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size_2))) ”
  &&  “ (retval > 0) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) = (bits ÷ 32 )) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) = (bits % ( 32 ) )) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0) ”
  &&  “ (1 <= (unsigned_last_nbits ((bits % ( 32 ) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) < 32) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) = ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = retval) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap_2))) ”
  &&  “ (u__mp_d = retval_2) ”
  &&  “ (retval_2 = u__mp_d) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full u__mp_d retval l )
  **  (UIntArray.undef_seg u__mp_d retval (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) )
  **  (UIntArray.undef_seg u__mp_d (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap_2)) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (z__mp_alloc >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH6 : (same_sign z size )) (PreH7 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)))) (PreH8 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (r = u)) (PreH12 : (bits >= 0)) (PreH13 : (mpz_mul_2exp_fits z bits )) (PreH14 : (same_sign z size )) (PreH15 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (size_2: Z)  (cap_2: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size_2))) ”
  &&  “ (retval > 0) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) = (bits ÷ 32 )) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) = (bits % ( 32 ) )) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0) ”
  &&  “ (1 <= (unsigned_last_nbits ((bits % ( 32 ) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) < 32) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = retval) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap_2)))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.full retval_2 retval l )
  **  (UIntArray.undef_seg retval_2 retval (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) )
  **  (UIntArray.undef_seg retval_2 (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 )) (cap_2)) )
).

Definition mpz_mul_2exp_entail_wit_3 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l)) * (Z.pow (2) (shift)) ))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (un = (Zabs (size)))) (PreH10 : (un > 0)) (PreH11 : (limbs = (bits ÷ 32 ))) (PreH12 : (limbs >= 0)) (PreH13 : (shift = (bits % ( 32 ) ))) (PreH14 : (shift > 0)) (PreH15 : (1 <= shift)) (PreH16 : (shift < 32)) (PreH17 : (rn = ((un + limbs ) + 1 ))) (PreH18 : (rn <= INT_MAX)) (PreH19 : ((un + limbs ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (l)) = un)) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH23 : ((last (l) (1)) >= 1)) (PreH24 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH25 : (u__mp_d = rp)) (PreH26 : (rp = u__mp_d)),
  (UIntArray.undef_seg u__mp_d 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
|--
  EX (l_in: (@list Z))  (l_out_2: (@list Z))  (size_2: Z)  (cap_2: Z)  (u__mp_alloc_2: Z)  (u__mp_d_2: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (un = (Zabs (size_2))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out_2)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out_2)) + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc_2 = (Z.max (rn) (cap_2))) ”
  &&  “ (u__mp_d_2 = rp) ”
  &&  “ (rp = u__mp_d_2) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d_2)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out_2 )
  **  (UIntArray.undef_seg rp (un + limbs ) rn )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap_2)) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = un)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((list_to_Z (UINT_MOD) (l)) * (Z.pow (2) (shift)) ))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (un = (Zabs (size)))) (PreH10 : (un > 0)) (PreH11 : (limbs = (bits ÷ 32 ))) (PreH12 : (limbs >= 0)) (PreH13 : (shift = (bits % ( 32 ) ))) (PreH14 : (shift > 0)) (PreH15 : (1 <= shift)) (PreH16 : (shift < 32)) (PreH17 : (rn = ((un + limbs ) + 1 ))) (PreH18 : (rn <= INT_MAX)) (PreH19 : ((un + limbs ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (l)) = un)) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH23 : ((last (l) (1)) >= 1)) (PreH24 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH25 : (u__mp_d = rp)) (PreH26 : (rp = u__mp_d)),
  (UIntArray.undef_seg u__mp_d 0 limbs )
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
|--
  EX (l_in: (@list Z))  (cap_2: Z) ,
  “ (u__mp_d = rp) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap_2))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap_2))) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap_2) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.undef_seg rp (un + limbs ) rn )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap_2)) )
).

Definition mpz_mul_2exp_entail_wit_4 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (same_sign z size )) (PreH3 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)))) (PreH4 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (r = u)) (PreH8 : (bits >= 0)) (PreH9 : (mpz_mul_2exp_fits z bits )) (PreH10 : (same_sign z size )) (PreH11 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (size_2: Z)  (cap_2: Z)  (u__mp_alloc: Z)  (u__mp_d: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size_2))) ”
  &&  “ (retval > 0) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) = (bits ÷ 32 )) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) = (bits % ( 32 ) )) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) = 0) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) = (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) )) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
  &&  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = retval) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap_2))) ”
  &&  “ (u__mp_d = retval_2) ”
  &&  “ (retval_2 = u__mp_d) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full u__mp_d retval l )
  **  (UIntArray.undef_seg u__mp_d retval (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) )
  **  (UIntArray.undef_seg u__mp_d (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap_2)) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (z__mp_alloc >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH6 : (same_sign z size )) (PreH7 : (z__mp_alloc = (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)))) (PreH8 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH9 : (retval <> 0)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (r = u)) (PreH12 : (bits >= 0)) (PreH13 : (mpz_mul_2exp_fits z bits )) (PreH14 : (same_sign z size )) (PreH15 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (size_2: Z)  (cap_2: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size_2))) ”
  &&  “ (retval > 0) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) = (bits ÷ 32 )) ”
  &&  “ ((signed_last_nbits ((bits ÷ 32 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) = (bits % ( 32 ) )) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) = 0) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) = (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) )) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
  &&  “ ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = retval) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap_2)))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.full retval_2 retval l )
  **  (UIntArray.undef_seg retval_2 retval (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) )
  **  (UIntArray.undef_seg retval_2 (retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) (Z.max (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 )) (cap_2)) )
).

Definition mpz_mul_2exp_entail_wit_5 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : ((rp + (limbs * sizeof(UINT))) = (u__mp_d + (limbs * sizeof(UINT))))) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (un = (Zabs (size)))) (PreH8 : (un > 0)) (PreH9 : (limbs = (bits ÷ 32 ))) (PreH10 : (limbs >= 0)) (PreH11 : (shift = (bits % ( 32 ) ))) (PreH12 : (shift = 0)) (PreH13 : (rn = (un + limbs ))) (PreH14 : (rn <= INT_MAX)) (PreH15 : ((un + limbs ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (l)) = un)) (PreH17 : (list_within_bound UINT_MOD l )) (PreH18 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH19 : ((last (l) (1)) >= 1)) (PreH20 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH21 : (u__mp_d = rp)) (PreH22 : (rp = u__mp_d)),
  (UIntArray.undef_seg u__mp_d 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
|--
  EX (l_2: (@list Z))  (size_2: Z)  (cap_2: Z)  (u__mp_alloc_2: Z)  (u__mp_d_2: Z) ,
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (un = (Zabs (size_2))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift = 0) ”
  &&  “ (rn = (un + limbs )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_2)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_2)) = (Zabs (z))) ”
  &&  “ ((last (l_2) (1)) >= 1) ”
  &&  “ (u__mp_alloc_2 = (Z.max (rn) (cap_2))) ”
  &&  “ (u__mp_d_2 = rp) ”
  &&  “ (rp = u__mp_d_2) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d_2)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l_2)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap_2)) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : ((rp + (limbs * sizeof(UINT))) = (u__mp_d + (limbs * sizeof(UINT))))) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (un = (Zabs (size)))) (PreH8 : (un > 0)) (PreH9 : (limbs = (bits ÷ 32 ))) (PreH10 : (limbs >= 0)) (PreH11 : (shift = (bits % ( 32 ) ))) (PreH12 : (shift = 0)) (PreH13 : (rn = (un + limbs ))) (PreH14 : (rn <= INT_MAX)) (PreH15 : ((un + limbs ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (l)) = un)) (PreH17 : (list_within_bound UINT_MOD l )) (PreH18 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH19 : ((last (l) (1)) >= 1)) (PreH20 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH21 : (u__mp_d = rp)) (PreH22 : (rp = u__mp_d)),
  (UIntArray.undef_seg u__mp_d 0 limbs )
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
|--
  EX (l_2: (@list Z))  (cap_2: Z) ,
  “ (((@sublist Z) (0) (un) (l)) = ((@sublist Z) (0) (un) (l_2))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap_2))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap_2))) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap_2) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift = 0) ”
  &&  “ (rn = (un + limbs )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_2)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_2)) = (Zabs (z))) ”
  &&  “ ((last (l_2) (1)) >= 1) ”
  &&  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap_2)) )
).

Definition mpz_mul_2exp_return_wit_1 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  EX (ptr_2: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) 0 ) ”
  &&  “ ((Zabs (0)) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs (0)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs (0)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_return_wit_2 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val <> 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-(rn - 0 )))
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (cy_val <= UINT_MAX)) (PreH2 : (cy_val >= 0)) (PreH3 : (u__mp_alloc <= INT_MAX)) (PreH4 : (u__mp_alloc >= INT_MIN)) (PreH5 : (size < 0)) (PreH6 : (((@Zlength Z) (l)) = limbs)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH9 : (cy_val <> 0)) (PreH10 : (r = u)) (PreH11 : (bits >= 0)) (PreH12 : (mpz_mul_2exp_fits z bits )) (PreH13 : (same_sign z size )) (PreH14 : ((Zabs (size)) <= cap)) (PreH15 : (un = (Zabs (size)))) (PreH16 : (un > 0)) (PreH17 : (limbs = (bits ÷ 32 ))) (PreH18 : (limbs >= 0)) (PreH19 : (shift = (bits % ( 32 ) ))) (PreH20 : (shift > 0)) (PreH21 : (1 <= shift)) (PreH22 : (shift < 32)) (PreH23 : (rn = ((un + limbs ) + 1 ))) (PreH24 : (rn <= INT_MAX)) (PreH25 : ((un + limbs ) <= INT_MAX)) (PreH26 : (((@Zlength Z) (l_in)) = un)) (PreH27 : (list_within_bound UINT_MOD l_in )) (PreH28 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH29 : ((last (l_in) (1)) >= 1)) (PreH30 : (((@Zlength Z) (l_out)) = un)) (PreH31 : (list_within_bound UINT_MOD l_out )) (PreH32 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH33 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH34 : (u__mp_d = rp)) (PreH35 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) (-(rn - 0 )) ) ”
  &&  “ ((Zabs ((-(rn - 0 )))) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((-(rn - 0 )))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs ((-(rn - 0 )))) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_return_wit_3 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size >= 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val <> 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (rn - 0 ))
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (cy_val <= UINT_MAX)) (PreH2 : (cy_val >= 0)) (PreH3 : (u__mp_alloc <= INT_MAX)) (PreH4 : (u__mp_alloc >= INT_MIN)) (PreH5 : (size >= 0)) (PreH6 : (((@Zlength Z) (l)) = limbs)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH9 : (cy_val <> 0)) (PreH10 : (r = u)) (PreH11 : (bits >= 0)) (PreH12 : (mpz_mul_2exp_fits z bits )) (PreH13 : (same_sign z size )) (PreH14 : ((Zabs (size)) <= cap)) (PreH15 : (un = (Zabs (size)))) (PreH16 : (un > 0)) (PreH17 : (limbs = (bits ÷ 32 ))) (PreH18 : (limbs >= 0)) (PreH19 : (shift = (bits % ( 32 ) ))) (PreH20 : (shift > 0)) (PreH21 : (1 <= shift)) (PreH22 : (shift < 32)) (PreH23 : (rn = ((un + limbs ) + 1 ))) (PreH24 : (rn <= INT_MAX)) (PreH25 : ((un + limbs ) <= INT_MAX)) (PreH26 : (((@Zlength Z) (l_in)) = un)) (PreH27 : (list_within_bound UINT_MOD l_in )) (PreH28 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH29 : ((last (l_in) (1)) >= 1)) (PreH30 : (((@Zlength Z) (l_out)) = un)) (PreH31 : (list_within_bound UINT_MOD l_out )) (PreH32 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH33 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH34 : (u__mp_d = rp)) (PreH35 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) (rn - 0 ) ) ”
  &&  “ ((Zabs ((rn - 0 ))) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((rn - 0 ))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs ((rn - 0 ))) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_return_wit_4 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val = 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-(rn - 1 )))
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (cy_val <= UINT_MAX)) (PreH2 : (cy_val >= 0)) (PreH3 : (u__mp_alloc <= INT_MAX)) (PreH4 : (u__mp_alloc >= INT_MIN)) (PreH5 : (size < 0)) (PreH6 : (((@Zlength Z) (l)) = limbs)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH9 : (cy_val = 0)) (PreH10 : (r = u)) (PreH11 : (bits >= 0)) (PreH12 : (mpz_mul_2exp_fits z bits )) (PreH13 : (same_sign z size )) (PreH14 : ((Zabs (size)) <= cap)) (PreH15 : (un = (Zabs (size)))) (PreH16 : (un > 0)) (PreH17 : (limbs = (bits ÷ 32 ))) (PreH18 : (limbs >= 0)) (PreH19 : (shift = (bits % ( 32 ) ))) (PreH20 : (shift > 0)) (PreH21 : (1 <= shift)) (PreH22 : (shift < 32)) (PreH23 : (rn = ((un + limbs ) + 1 ))) (PreH24 : (rn <= INT_MAX)) (PreH25 : ((un + limbs ) <= INT_MAX)) (PreH26 : (((@Zlength Z) (l_in)) = un)) (PreH27 : (list_within_bound UINT_MOD l_in )) (PreH28 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH29 : ((last (l_in) (1)) >= 1)) (PreH30 : (((@Zlength Z) (l_out)) = un)) (PreH31 : (list_within_bound UINT_MOD l_out )) (PreH32 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH33 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH34 : (u__mp_d = rp)) (PreH35 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) (-(rn - 1 )) ) ”
  &&  “ ((Zabs ((-(rn - 1 )))) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((-(rn - 1 )))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs ((-(rn - 1 )))) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_return_wit_5 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size >= 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val = 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (rn - 1 ))
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (cy_val <= UINT_MAX)) (PreH2 : (cy_val >= 0)) (PreH3 : (u__mp_alloc <= INT_MAX)) (PreH4 : (u__mp_alloc >= INT_MIN)) (PreH5 : (size >= 0)) (PreH6 : (((@Zlength Z) (l)) = limbs)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH9 : (cy_val = 0)) (PreH10 : (r = u)) (PreH11 : (bits >= 0)) (PreH12 : (mpz_mul_2exp_fits z bits )) (PreH13 : (same_sign z size )) (PreH14 : ((Zabs (size)) <= cap)) (PreH15 : (un = (Zabs (size)))) (PreH16 : (un > 0)) (PreH17 : (limbs = (bits ÷ 32 ))) (PreH18 : (limbs >= 0)) (PreH19 : (shift = (bits % ( 32 ) ))) (PreH20 : (shift > 0)) (PreH21 : (1 <= shift)) (PreH22 : (shift < 32)) (PreH23 : (rn = ((un + limbs ) + 1 ))) (PreH24 : (rn <= INT_MAX)) (PreH25 : ((un + limbs ) <= INT_MAX)) (PreH26 : (((@Zlength Z) (l_in)) = un)) (PreH27 : (list_within_bound UINT_MOD l_in )) (PreH28 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH29 : ((last (l_in) (1)) >= 1)) (PreH30 : (((@Zlength Z) (l_out)) = un)) (PreH31 : (list_within_bound UINT_MOD l_out )) (PreH32 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH33 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH34 : (u__mp_d = rp)) (PreH35 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) (rn - 1 ) ) ”
  &&  “ ((Zabs ((rn - 1 ))) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((rn - 1 ))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs ((rn - 1 ))) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_return_wit_6 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l_2)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l_2 )) (PreH4 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift = 0)) (PreH16 : (rn = (un + limbs ))) (PreH17 : (rn <= INT_MAX)) (PreH18 : ((un + limbs ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (l)) = un)) (PreH20 : (list_within_bound UINT_MOD l )) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH24 : (u__mp_d = rp)) (PreH25 : (rp = u__mp_d)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-rn))
  **  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (size < 0)) (PreH4 : (((@Zlength Z) (l_2)) = limbs)) (PreH5 : (list_within_bound UINT_MOD l_2 )) (PreH6 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH7 : (r = u)) (PreH8 : (bits >= 0)) (PreH9 : (mpz_mul_2exp_fits z bits )) (PreH10 : (same_sign z size )) (PreH11 : ((Zabs (size)) <= cap)) (PreH12 : (un = (Zabs (size)))) (PreH13 : (un > 0)) (PreH14 : (limbs = (bits ÷ 32 ))) (PreH15 : (limbs >= 0)) (PreH16 : (shift = (bits % ( 32 ) ))) (PreH17 : (shift = 0)) (PreH18 : (rn = (un + limbs ))) (PreH19 : (rn <= INT_MAX)) (PreH20 : ((un + limbs ) <= INT_MAX)) (PreH21 : (((@Zlength Z) (l)) = un)) (PreH22 : (list_within_bound UINT_MOD l )) (PreH23 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH24 : ((last (l) (1)) >= 1)) (PreH25 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH26 : (u__mp_d = rp)) (PreH27 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) (-rn) ) ”
  &&  “ ((Zabs ((-rn))) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((-rn))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs ((-rn))) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_return_wit_7 :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (size >= 0)) (PreH2 : (((@Zlength Z) (l_2)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l_2 )) (PreH4 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift = 0)) (PreH16 : (rn = (un + limbs ))) (PreH17 : (rn <= INT_MAX)) (PreH18 : ((un + limbs ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (l)) = un)) (PreH20 : (list_within_bound UINT_MOD l )) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH24 : (u__mp_d = rp)) (PreH25 : (rp = u__mp_d)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rn)
  **  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (size >= 0)) (PreH4 : (((@Zlength Z) (l_2)) = limbs)) (PreH5 : (list_within_bound UINT_MOD l_2 )) (PreH6 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH7 : (r = u)) (PreH8 : (bits >= 0)) (PreH9 : (mpz_mul_2exp_fits z bits )) (PreH10 : (same_sign z size )) (PreH11 : ((Zabs (size)) <= cap)) (PreH12 : (un = (Zabs (size)))) (PreH13 : (un > 0)) (PreH14 : (limbs = (bits ÷ 32 ))) (PreH15 : (limbs >= 0)) (PreH16 : (shift = (bits % ( 32 ) ))) (PreH17 : (shift = 0)) (PreH18 : (rn = (un + limbs ))) (PreH19 : (rn <= INT_MAX)) (PreH20 : ((un + limbs ) <= INT_MAX)) (PreH21 : (((@Zlength Z) (l)) = un)) (PreH22 : (list_within_bound UINT_MOD l )) (PreH23 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH24 : ((last (l) (1)) >= 1)) (PreH25 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH26 : (u__mp_d = rp)) (PreH27 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (z * (Z.pow (2) (bits)) ) rn ) ”
  &&  “ ((Zabs (rn)) <= cap_2) ”
  &&  “ (r = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs (rn)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((z * (Z.pow (2) (bits)) ))) (Zabs (rn)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_mul_2exp_partial_solve_wit_1_pure :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |->_)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (size >= INT_MIN)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |->_)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_mul_2exp_partial_solve_wit_1_pure_split_goal_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (size >= INT_MIN)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |->_)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "limbs" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_mul_2exp_partial_solve_wit_1_aux :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_mul_2exp_partial_solve_wit_1 := mpz_mul_2exp_partial_solve_wit_1_pure -> mpz_mul_2exp_partial_solve_wit_1_aux.

Definition mpz_mul_2exp_partial_solve_wit_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (r = u)) (PreH4 : (bits >= 0)) (PreH5 : (mpz_mul_2exp_fits z bits )) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (retval = 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_mul_2exp_partial_solve_wit_3_pure :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (cap >= 0) ”
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (size <= INT_MAX)) (PreH6 : ((signed_last_nbits ((bits ÷ 32 )) (32)) <= INT_MAX)) (PreH7 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : ((signed_last_nbits ((bits ÷ 32 )) (32)) >= INT_MIN)) (PreH12 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH15 : (retval <> 0)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (r = u)) (PreH18 : (bits >= 0)) (PreH19 : (mpz_mul_2exp_fits z bits )) (PreH20 : (same_sign z size )) (PreH21 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= 0) ”
).

Definition mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (size <= INT_MAX)) (PreH6 : ((signed_last_nbits ((bits ÷ 32 )) (32)) <= INT_MAX)) (PreH7 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : ((signed_last_nbits ((bits ÷ 32 )) (32)) >= INT_MIN)) (PreH12 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH15 : (retval <> 0)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (r = u)) (PreH18 : (bits >= 0)) (PreH19 : (mpz_mul_2exp_fits z bits )) (PreH20 : (same_sign z size )) (PreH21 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
.

Definition mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (size <= INT_MAX)) (PreH6 : ((signed_last_nbits ((bits ÷ 32 )) (32)) <= INT_MAX)) (PreH7 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : ((signed_last_nbits ((bits ÷ 32 )) (32)) >= INT_MIN)) (PreH12 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH15 : (retval <> 0)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (r = u)) (PreH18 : (bits >= 0)) (PreH19 : (mpz_mul_2exp_fits z bits )) (PreH20 : (same_sign z size )) (PreH21 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= 0) ”
.

Definition mpz_mul_2exp_partial_solve_wit_3_aux :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) >= 0) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 0 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_mul_2exp_partial_solve_wit_3 := mpz_mul_2exp_partial_solve_wit_3_pure -> mpz_mul_2exp_partial_solve_wit_3_aux.

Definition mpz_mul_2exp_partial_solve_wit_4_pure :=
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (cap >= 0) ”
) \/
(
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (size <= INT_MAX)) (PreH6 : ((signed_last_nbits ((bits ÷ 32 )) (32)) <= INT_MAX)) (PreH7 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : ((signed_last_nbits ((bits ÷ 32 )) (32)) >= INT_MIN)) (PreH12 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH15 : (retval <> 0)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (r = u)) (PreH18 : (bits >= 0)) (PreH19 : (mpz_mul_2exp_fits z bits )) (PreH20 : (same_sign z size )) (PreH21 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= 0) ”
).

Definition mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_1 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (size <= INT_MAX)) (PreH6 : ((signed_last_nbits ((bits ÷ 32 )) (32)) <= INT_MAX)) (PreH7 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : ((signed_last_nbits ((bits ÷ 32 )) (32)) >= INT_MIN)) (PreH12 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH15 : (retval <> 0)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (r = u)) (PreH18 : (bits >= 0)) (PreH19 : (mpz_mul_2exp_fits z bits )) (PreH20 : (same_sign z size )) (PreH21 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
.

Definition mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_2 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (bits <= UINT64_MAX)) (PreH2 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (size <= INT_MAX)) (PreH6 : ((signed_last_nbits ((bits ÷ 32 )) (32)) <= INT_MAX)) (PreH7 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : ((signed_last_nbits ((bits ÷ 32 )) (32)) >= INT_MIN)) (PreH12 : (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH15 : (retval <> 0)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (r = u)) (PreH18 : (bits >= 0)) (PreH19 : (mpz_mul_2exp_fits z bits )) (PreH20 : (same_sign z size )) (PreH21 : ((Zabs (size)) <= cap)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((( &( "un" ) )) # Int  |-> retval)
  **  ((( &( "rn" ) )) # Int  |-> ((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ))
  **  ((( &( "limbs" ) )) # Int  |-> (signed_last_nbits ((bits ÷ 32 )) (32)))
  **  ((( &( "shift" ) )) # UInt  |-> (unsigned_last_nbits ((bits % ( 32 ) )) (32)))
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= 0) ”
.

Definition mpz_mul_2exp_partial_solve_wit_4_aux :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (r = u)) (PreH5 : (bits >= 0)) (PreH6 : (mpz_mul_2exp_fits z bits )) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) >= 0) ”
  &&  “ (((retval + (signed_last_nbits ((bits ÷ 32 )) (32)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((unsigned_last_nbits ((bits % ( 32 ) )) (32)) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_mul_2exp_partial_solve_wit_4 := mpz_mul_2exp_partial_solve_wit_4_pure -> mpz_mul_2exp_partial_solve_wit_4_aux.

Definition mpz_mul_2exp_partial_solve_wit_5 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift > 0)) (PreH12 : (1 <= shift)) (PreH13 : (shift < 32)) (PreH14 : (rn = ((un + limbs ) + 1 ))) (PreH15 : (rn <= INT_MAX)) (PreH16 : ((un + limbs ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (l)) = un)) (PreH18 : (list_within_bound UINT_MOD l )) (PreH19 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH20 : ((last (l) (1)) >= 1)) (PreH21 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH22 : (u__mp_d = rp)) (PreH23 : (rp = u__mp_d)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full u__mp_d un l )
  **  (UIntArray.undef_seg u__mp_d un (un + limbs ) )
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (un > 0) ”
  &&  “ (limbs >= 0) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ ((rp + (limbs * sizeof(UINT))) = (u__mp_d + (limbs * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  (UIntArray.full u__mp_d un l )
  **  (UIntArray.undef_seg u__mp_d un (un + limbs ) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_6 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift > 0)) (PreH12 : (1 <= shift)) (PreH13 : (shift < 32)) (PreH14 : (rn = ((un + limbs ) + 1 ))) (PreH15 : (rn <= INT_MAX)) (PreH16 : ((un + limbs ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_in)) = un)) (PreH18 : (list_within_bound UINT_MOD l_in )) (PreH19 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH20 : ((last (l_in) (1)) >= 1)) (PreH21 : (((@Zlength Z) (l_out)) = un)) (PreH22 : (list_within_bound UINT_MOD l_out )) (PreH23 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH24 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH25 : (u__mp_d = rp)) (PreH26 : (rp = u__mp_d)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp (un + limbs ) rn )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_missing_i rp (rn - 1 ) (un + limbs ) rn )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_7 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift = 0)) (PreH12 : (rn = (un + limbs ))) (PreH13 : (rn <= INT_MAX)) (PreH14 : ((un + limbs ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = un)) (PreH16 : (list_within_bound UINT_MOD l )) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH18 : ((last (l) (1)) >= 1)) (PreH19 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH20 : (u__mp_d = rp)) (PreH21 : (rp = u__mp_d)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full u__mp_d un l )
  **  (UIntArray.undef_seg u__mp_d un (un + limbs ) )
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (un >= 0) ”
  &&  “ (limbs >= 0) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ ((rp + (limbs * sizeof(UINT))) = (u__mp_d + (limbs * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift = 0) ”
  &&  “ (rn = (un + limbs )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  (UIntArray.full u__mp_d un l )
  **  (UIntArray.undef_seg u__mp_d un (un + limbs ) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg u__mp_d (un + limbs ) (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_8 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (cy_val <> 0)) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (un = (Zabs (size)))) (PreH8 : (un > 0)) (PreH9 : (limbs = (bits ÷ 32 ))) (PreH10 : (limbs >= 0)) (PreH11 : (shift = (bits % ( 32 ) ))) (PreH12 : (shift > 0)) (PreH13 : (1 <= shift)) (PreH14 : (shift < 32)) (PreH15 : (rn = ((un + limbs ) + 1 ))) (PreH16 : (rn <= INT_MAX)) (PreH17 : ((un + limbs ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_in)) = un)) (PreH19 : (list_within_bound UINT_MOD l_in )) (PreH20 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH21 : ((last (l_in) (1)) >= 1)) (PreH22 : (((@Zlength Z) (l_out)) = un)) (PreH23 : (list_within_bound UINT_MOD l_out )) (PreH24 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH25 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH26 : (u__mp_d = rp)) (PreH27 : (rp = u__mp_d)),
  (UIntArray.undef_seg rp ((un + limbs ) + 1 ) rn )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (limbs >= 0) ”
  &&  “ (limbs <= INT_MAX) ”
  &&  “ (cy_val <> 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  (UIntArray.undef_seg rp 0 limbs )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_9 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (cy_val = 0)) (PreH2 : (r = u)) (PreH3 : (bits >= 0)) (PreH4 : (mpz_mul_2exp_fits z bits )) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (un = (Zabs (size)))) (PreH8 : (un > 0)) (PreH9 : (limbs = (bits ÷ 32 ))) (PreH10 : (limbs >= 0)) (PreH11 : (shift = (bits % ( 32 ) ))) (PreH12 : (shift > 0)) (PreH13 : (1 <= shift)) (PreH14 : (shift < 32)) (PreH15 : (rn = ((un + limbs ) + 1 ))) (PreH16 : (rn <= INT_MAX)) (PreH17 : ((un + limbs ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_in)) = un)) (PreH19 : (list_within_bound UINT_MOD l_in )) (PreH20 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH21 : ((last (l_in) (1)) >= 1)) (PreH22 : (((@Zlength Z) (l_out)) = un)) (PreH23 : (list_within_bound UINT_MOD l_out )) (PreH24 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH25 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH26 : (u__mp_d = rp)) (PreH27 : (rp = u__mp_d)),
  (UIntArray.undef_seg rp ((un + limbs ) + 1 ) rn )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (limbs >= 0) ”
  &&  “ (limbs <= INT_MAX) ”
  &&  “ (cy_val = 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  (UIntArray.undef_seg rp 0 limbs )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_10 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z)  (PreH1 : (r = u)) (PreH2 : (bits >= 0)) (PreH3 : (mpz_mul_2exp_fits z bits )) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (un = (Zabs (size)))) (PreH7 : (un > 0)) (PreH8 : (limbs = (bits ÷ 32 ))) (PreH9 : (limbs >= 0)) (PreH10 : (shift = (bits % ( 32 ) ))) (PreH11 : (shift = 0)) (PreH12 : (rn = (un + limbs ))) (PreH13 : (rn <= INT_MAX)) (PreH14 : ((un + limbs ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) = un)) (PreH16 : (list_within_bound UINT_MOD l )) (PreH17 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH18 : ((last (l) (1)) >= 1)) (PreH19 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH20 : (u__mp_d = rp)) (PreH21 : (rp = u__mp_d)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg rp 0 limbs )
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (limbs >= 0) ”
  &&  “ (limbs <= INT_MAX) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift = 0) ”
  &&  “ (rn = (un + limbs )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  (UIntArray.undef_seg rp 0 limbs )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_11 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val <> 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (size < 0) ”
  &&  “ (((@Zlength Z) (l)) = limbs) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  “ (cy_val <> 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_12 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size >= 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val <> 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (size >= 0) ”
  &&  “ (((@Zlength Z) (l)) = limbs) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  “ (cy_val <> 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_13 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val = 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (size < 0) ”
  &&  “ (((@Zlength Z) (l)) = limbs) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  “ (cy_val = 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_14 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l_in: (@list Z)) (l_out: (@list Z)) (size: Z) (cap: Z) (cy_val: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l: (@list Z))  (PreH1 : (size >= 0)) (PreH2 : (((@Zlength Z) (l)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : ((list_to_Z (UINT_MOD) (l)) = 0)) (PreH5 : (cy_val = 0)) (PreH6 : (r = u)) (PreH7 : (bits >= 0)) (PreH8 : (mpz_mul_2exp_fits z bits )) (PreH9 : (same_sign z size )) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (un = (Zabs (size)))) (PreH12 : (un > 0)) (PreH13 : (limbs = (bits ÷ 32 ))) (PreH14 : (limbs >= 0)) (PreH15 : (shift = (bits % ( 32 ) ))) (PreH16 : (shift > 0)) (PreH17 : (1 <= shift)) (PreH18 : (shift < 32)) (PreH19 : (rn = ((un + limbs ) + 1 ))) (PreH20 : (rn <= INT_MAX)) (PreH21 : ((un + limbs ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (l_in)) = un)) (PreH23 : (list_within_bound UINT_MOD l_in )) (PreH24 : ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z)))) (PreH25 : ((last (l_in) (1)) >= 1)) (PreH26 : (((@Zlength Z) (l_out)) = un)) (PreH27 : (list_within_bound UINT_MOD l_out )) (PreH28 : (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) ))) (PreH29 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH30 : (u__mp_d = rp)) (PreH31 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
|--
  “ (size >= 0) ”
  &&  “ (((@Zlength Z) (l)) = limbs) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  “ (cy_val = 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift > 0) ”
  &&  “ (1 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (rn = ((un + limbs ) + 1 )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_in)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_in ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_in)) = (Zabs (z))) ”
  &&  “ ((last (l_in) (1)) >= 1) ”
  &&  “ (((@Zlength Z) (l_out)) = un) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (cy_val * (Z.pow (UINT_MOD) (un)) ) ) = ((Zabs (z)) * (Z.pow (2) (shift)) )) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.full rp limbs l )
  **  (((rp + ((rn - 1 ) * sizeof(UINT)))) # UInt  |-> cy_val)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un l_out )
  **  (UIntArray.undef_seg rp rn (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_15 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (size < 0)) (PreH2 : (((@Zlength Z) (l_2)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l_2 )) (PreH4 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift = 0)) (PreH16 : (rn = (un + limbs ))) (PreH17 : (rn <= INT_MAX)) (PreH18 : ((un + limbs ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (l)) = un)) (PreH20 : (list_within_bound UINT_MOD l )) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH24 : (u__mp_d = rp)) (PreH25 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (size < 0) ”
  &&  “ (((@Zlength Z) (l_2)) = limbs) ”
  &&  “ (list_within_bound UINT_MOD l_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_2)) = 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift = 0) ”
  &&  “ (rn = (un + limbs )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
.

Definition mpz_mul_2exp_partial_solve_wit_16 :=
forall (z: Z) (r: Z) (u: Z) (bits: Z) (l: (@list Z)) (size: Z) (cap: Z) (un: Z) (limbs: Z) (shift: Z) (rn: Z) (u__mp_alloc: Z) (u__mp_d: Z) (rp: Z) (l_2: (@list Z))  (PreH1 : (size >= 0)) (PreH2 : (((@Zlength Z) (l_2)) = limbs)) (PreH3 : (list_within_bound UINT_MOD l_2 )) (PreH4 : ((list_to_Z (UINT_MOD) (l_2)) = 0)) (PreH5 : (r = u)) (PreH6 : (bits >= 0)) (PreH7 : (mpz_mul_2exp_fits z bits )) (PreH8 : (same_sign z size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (un = (Zabs (size)))) (PreH11 : (un > 0)) (PreH12 : (limbs = (bits ÷ 32 ))) (PreH13 : (limbs >= 0)) (PreH14 : (shift = (bits % ( 32 ) ))) (PreH15 : (shift = 0)) (PreH16 : (rn = (un + limbs ))) (PreH17 : (rn <= INT_MAX)) (PreH18 : ((un + limbs ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (l)) = un)) (PreH20 : (list_within_bound UINT_MOD l )) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_alloc = (Z.max (rn) (cap)))) (PreH24 : (u__mp_d = rp)) (PreH25 : (rp = u__mp_d)),
  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
|--
  “ (size >= 0) ”
  &&  “ (((@Zlength Z) (l_2)) = limbs) ”
  &&  “ (list_within_bound UINT_MOD l_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_2)) = 0) ”
  &&  “ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (un = (Zabs (size))) ”
  &&  “ (un > 0) ”
  &&  “ (limbs = (bits ÷ 32 )) ”
  &&  “ (limbs >= 0) ”
  &&  “ (shift = (bits % ( 32 ) )) ”
  &&  “ (shift = 0) ”
  &&  “ (rn = (un + limbs )) ”
  &&  “ (rn <= INT_MAX) ”
  &&  “ ((un + limbs ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = un) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_alloc = (Z.max (rn) (cap))) ”
  &&  “ (u__mp_d = rp) ”
  &&  “ (rp = u__mp_d) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.full rp limbs l_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.seg (rp + (limbs * sizeof(UINT))) 0 un ((@sublist Z) (0) (un) (l)) )
  **  (UIntArray.undef_seg rp (un + limbs ) (Z.max (rn) (cap)) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_copyd_safety_wit_1 : mpn_copyd_safety_wit_1.
Axiom proof_of_mpn_copyd_safety_wit_2_off_zero : mpn_copyd_safety_wit_2_off_zero.
Axiom proof_of_mpn_copyd_safety_wit_3_off_zero : mpn_copyd_safety_wit_3_off_zero.
Axiom proof_of_mpn_copyd_safety_wit_4_off_pos : mpn_copyd_safety_wit_4_off_pos.
Axiom proof_of_mpn_copyd_safety_wit_5_off_pos : mpn_copyd_safety_wit_5_off_pos.
Axiom proof_of_mpn_copyd_safety_wit_6_off_zero : mpn_copyd_safety_wit_6_off_zero.
Axiom proof_of_mpn_copyd_safety_wit_7_off_pos : mpn_copyd_safety_wit_7_off_pos.
Axiom proof_of_mpn_copyd_safety_wit_8_off_zero : mpn_copyd_safety_wit_8_off_zero.
Axiom proof_of_mpn_copyd_safety_wit_9_off_zero : mpn_copyd_safety_wit_9_off_zero.
Axiom proof_of_mpn_copyd_safety_wit_10_off_pos : mpn_copyd_safety_wit_10_off_pos.
Axiom proof_of_mpn_copyd_safety_wit_11_off_pos : mpn_copyd_safety_wit_11_off_pos.
Axiom proof_of_mpn_copyd_entail_wit_1_off_zero : mpn_copyd_entail_wit_1_off_zero.
Axiom proof_of_mpn_copyd_entail_wit_2_off_pos : mpn_copyd_entail_wit_2_off_pos.
Axiom proof_of_mpn_copyd_entail_wit_3_off_zero : mpn_copyd_entail_wit_3_off_zero.
Axiom proof_of_mpn_copyd_entail_wit_4_off_pos : mpn_copyd_entail_wit_4_off_pos.
Axiom proof_of_mpn_copyd_entail_wit_5_off_pos : mpn_copyd_entail_wit_5_off_pos.
Axiom proof_of_mpn_copyd_entail_wit_6_off_zero : mpn_copyd_entail_wit_6_off_zero.
Axiom proof_of_mpn_copyd_entail_wit_7_off_pos : mpn_copyd_entail_wit_7_off_pos.
Axiom proof_of_mpn_copyd_return_wit_1_off_zero : mpn_copyd_return_wit_1_off_zero.
Axiom proof_of_mpn_copyd_return_wit_2_off_pos : mpn_copyd_return_wit_2_off_pos.
Axiom proof_of_mpn_copyd_partial_solve_wit_1 : mpn_copyd_partial_solve_wit_1.
Axiom proof_of_mpn_copyd_partial_solve_wit_2_off_zero : mpn_copyd_partial_solve_wit_2_off_zero.
Axiom proof_of_mpn_copyd_partial_solve_wit_3_off_pos : mpn_copyd_partial_solve_wit_3_off_pos.
Axiom proof_of_mpn_copyd_partial_solve_wit_4_off_zero : mpn_copyd_partial_solve_wit_4_off_zero.
Axiom proof_of_mpn_copyd_partial_solve_wit_5_off_zero : mpn_copyd_partial_solve_wit_5_off_zero.
Axiom proof_of_mpn_copyd_partial_solve_wit_6_off_pos : mpn_copyd_partial_solve_wit_6_off_pos.
Axiom proof_of_mpn_copyd_partial_solve_wit_7_off_pos : mpn_copyd_partial_solve_wit_7_off_pos.
Axiom proof_of_mpn_copyd_which_implies_wit_1 : mpn_copyd_which_implies_wit_1.
Axiom proof_of_mpn_copyd_which_implies_wit_2 : mpn_copyd_which_implies_wit_2.
Axiom proof_of_mpn_copyd_which_implies_wit_3 : mpn_copyd_which_implies_wit_3.
Axiom proof_of_mpn_zero_safety_wit_1 : mpn_zero_safety_wit_1.
Axiom proof_of_mpn_zero_safety_wit_2 : mpn_zero_safety_wit_2.
Axiom proof_of_mpn_zero_safety_wit_3 : mpn_zero_safety_wit_3.
Axiom proof_of_mpn_zero_safety_wit_4 : mpn_zero_safety_wit_4.
Axiom proof_of_mpn_zero_safety_wit_5 : mpn_zero_safety_wit_5.
Axiom proof_of_mpn_zero_safety_wit_6 : mpn_zero_safety_wit_6.
Axiom proof_of_mpn_zero_entail_wit_1 : mpn_zero_entail_wit_1.
Axiom proof_of_mpn_zero_entail_wit_2 : mpn_zero_entail_wit_2.
Axiom proof_of_mpn_zero_return_wit_1 : mpn_zero_return_wit_1.
Axiom proof_of_mpn_zero_partial_solve_wit_1 : mpn_zero_partial_solve_wit_1.
Axiom proof_of_mpn_zero_partial_solve_wit_2 : mpn_zero_partial_solve_wit_2.
Axiom proof_of_mpn_zero_partial_solve_wit_3 : mpn_zero_partial_solve_wit_3.
Axiom proof_of_mpn_zero_which_implies_wit_1 : mpn_zero_which_implies_wit_1.
Axiom proof_of_mpn_zero_which_implies_wit_2 : mpn_zero_which_implies_wit_2.
Axiom proof_of_mpz_mul_2exp_safety_wit_1 : mpz_mul_2exp_safety_wit_1.
Axiom proof_of_mpz_mul_2exp_safety_wit_2 : mpz_mul_2exp_safety_wit_2.
Axiom proof_of_mpz_mul_2exp_safety_wit_3 : mpz_mul_2exp_safety_wit_3.
Axiom proof_of_mpz_mul_2exp_safety_wit_4 : mpz_mul_2exp_safety_wit_4.
Axiom proof_of_mpz_mul_2exp_safety_wit_5 : mpz_mul_2exp_safety_wit_5.
Axiom proof_of_mpz_mul_2exp_safety_wit_6 : mpz_mul_2exp_safety_wit_6.
Axiom proof_of_mpz_mul_2exp_safety_wit_7 : mpz_mul_2exp_safety_wit_7.
Axiom proof_of_mpz_mul_2exp_safety_wit_8 : mpz_mul_2exp_safety_wit_8.
Axiom proof_of_mpz_mul_2exp_safety_wit_9 : mpz_mul_2exp_safety_wit_9.
Axiom proof_of_mpz_mul_2exp_safety_wit_10 : mpz_mul_2exp_safety_wit_10.
Axiom proof_of_mpz_mul_2exp_safety_wit_11 : mpz_mul_2exp_safety_wit_11.
Axiom proof_of_mpz_mul_2exp_safety_wit_12 : mpz_mul_2exp_safety_wit_12.
Axiom proof_of_mpz_mul_2exp_safety_wit_13 : mpz_mul_2exp_safety_wit_13.
Axiom proof_of_mpz_mul_2exp_safety_wit_14 : mpz_mul_2exp_safety_wit_14.
Axiom proof_of_mpz_mul_2exp_safety_wit_15 : mpz_mul_2exp_safety_wit_15.
Axiom proof_of_mpz_mul_2exp_safety_wit_16 : mpz_mul_2exp_safety_wit_16.
Axiom proof_of_mpz_mul_2exp_safety_wit_17 : mpz_mul_2exp_safety_wit_17.
Axiom proof_of_mpz_mul_2exp_safety_wit_18 : mpz_mul_2exp_safety_wit_18.
Axiom proof_of_mpz_mul_2exp_safety_wit_19 : mpz_mul_2exp_safety_wit_19.
Axiom proof_of_mpz_mul_2exp_safety_wit_20 : mpz_mul_2exp_safety_wit_20.
Axiom proof_of_mpz_mul_2exp_safety_wit_21 : mpz_mul_2exp_safety_wit_21.
Axiom proof_of_mpz_mul_2exp_safety_wit_22 : mpz_mul_2exp_safety_wit_22.
Axiom proof_of_mpz_mul_2exp_safety_wit_23 : mpz_mul_2exp_safety_wit_23.
Axiom proof_of_mpz_mul_2exp_safety_wit_24 : mpz_mul_2exp_safety_wit_24.
Axiom proof_of_mpz_mul_2exp_safety_wit_25 : mpz_mul_2exp_safety_wit_25.
Axiom proof_of_mpz_mul_2exp_entail_wit_1 : mpz_mul_2exp_entail_wit_1.
Axiom proof_of_mpz_mul_2exp_entail_wit_2 : mpz_mul_2exp_entail_wit_2.
Axiom proof_of_mpz_mul_2exp_entail_wit_3 : mpz_mul_2exp_entail_wit_3.
Axiom proof_of_mpz_mul_2exp_entail_wit_4 : mpz_mul_2exp_entail_wit_4.
Axiom proof_of_mpz_mul_2exp_entail_wit_5 : mpz_mul_2exp_entail_wit_5.
Axiom proof_of_mpz_mul_2exp_return_wit_1 : mpz_mul_2exp_return_wit_1.
Axiom proof_of_mpz_mul_2exp_return_wit_2 : mpz_mul_2exp_return_wit_2.
Axiom proof_of_mpz_mul_2exp_return_wit_3 : mpz_mul_2exp_return_wit_3.
Axiom proof_of_mpz_mul_2exp_return_wit_4 : mpz_mul_2exp_return_wit_4.
Axiom proof_of_mpz_mul_2exp_return_wit_5 : mpz_mul_2exp_return_wit_5.
Axiom proof_of_mpz_mul_2exp_return_wit_6 : mpz_mul_2exp_return_wit_6.
Axiom proof_of_mpz_mul_2exp_return_wit_7 : mpz_mul_2exp_return_wit_7.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_1_pure : mpz_mul_2exp_partial_solve_wit_1_pure.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_1 : mpz_mul_2exp_partial_solve_wit_1.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_2 : mpz_mul_2exp_partial_solve_wit_2.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_3_pure : mpz_mul_2exp_partial_solve_wit_3_pure.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_3 : mpz_mul_2exp_partial_solve_wit_3.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_4_pure : mpz_mul_2exp_partial_solve_wit_4_pure.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_4 : mpz_mul_2exp_partial_solve_wit_4.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_5 : mpz_mul_2exp_partial_solve_wit_5.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_6 : mpz_mul_2exp_partial_solve_wit_6.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_7 : mpz_mul_2exp_partial_solve_wit_7.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_8 : mpz_mul_2exp_partial_solve_wit_8.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_9 : mpz_mul_2exp_partial_solve_wit_9.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_10 : mpz_mul_2exp_partial_solve_wit_10.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_11 : mpz_mul_2exp_partial_solve_wit_11.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_12 : mpz_mul_2exp_partial_solve_wit_12.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_13 : mpz_mul_2exp_partial_solve_wit_13.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_14 : mpz_mul_2exp_partial_solve_wit_14.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_15 : mpz_mul_2exp_partial_solve_wit_15.
Axiom proof_of_mpz_mul_2exp_partial_solve_wit_16 : mpz_mul_2exp_partial_solve_wit_16.

End VC_Correct.
