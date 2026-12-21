From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1077 Require Import flower_arrangement_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1077 Require Import flower_arrangement_c_program_spec.
Import flower_arrangement_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1077.flower_arrangement_lib.
Local Open Scope sac_scope.

(*----- Function flower_arrangement -----*)

Definition flower_arrangement_safety_wit_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (((@Zlength Z) (a)) = n)) (PreH6 : (FlowerCapsBounded a )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray.full limits n a )
  **  (IntArray.undef_full dp (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j <= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
  **  (IntArray.undef_seg dp j (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_3 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j <= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  (IntArray.seg dp 0 (j + 1 ) ((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg dp (j + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition flower_arrangement_safety_wit_4 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j <= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  (IntArray.seg dp 0 (j + 1 ) ((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg dp (j + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flower_arrangement_safety_wit_5 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j > m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
  **  (IntArray.undef_seg dp j (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_6 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j > m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
  **  (IntArray.undef_seg dp j (m + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flower_arrangement_safety_wit_7 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j > m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full dp j ((@replace_Znth Z) (0) (1) (zeros_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_8 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 100)) (PreH9 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH14 : (FlowerCapsBounded a )) (PreH15 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_9 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_10 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flower_arrangement_safety_wit_11 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ (((sum_2 + (Znth (j - k ) d 0) ) <> (INT_MIN)) \/ (1000007 <> (-1))) ”
  &&  “ (1000007 <> 0) ”
.

Definition flower_arrangement_safety_wit_12 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ ((sum_2 + (Znth (j - k ) d 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + (Znth (j - k ) d 0) )) ”
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ ((sum_2 + (Znth (j - k ) d 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + (Znth (j - k ) d 0) )) ”
).

Definition flower_arrangement_safety_wit_12_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ ((sum_2 + (Znth (j - k ) d 0) ) <= INT_MAX) ”
.

Definition flower_arrangement_safety_wit_12_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ ((INT_MIN) <= (sum_2 + (Znth (j - k ) d 0) )) ”
.

Definition flower_arrangement_safety_wit_13 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ ((j - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - k )) ”
.

Definition flower_arrangement_safety_wit_14 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ (1000007 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000007) ”
.

Definition flower_arrangement_safety_wit_15 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> ((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ))
  **  (IntArray.full limits n a )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition flower_arrangement_safety_wit_16 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> ((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ))
  **  (IntArray.full limits n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flower_arrangement_safety_wit_17 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > cap)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (1 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= k)) (PreH14 : (k <= (cap + 1 ))) (PreH15 : (k <= (j + 1 ))) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 < 1000007)) (PreH18 : (((@Zlength Z) (a)) = n)) (PreH19 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH20 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH21 : (FlowerCapsBounded a )) (PreH22 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) ((@replace_Znth Z) (j) (sum_2) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition flower_arrangement_safety_wit_18 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > cap)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (1 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= k)) (PreH14 : (k <= (cap + 1 ))) (PreH15 : (k <= (j + 1 ))) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 < 1000007)) (PreH18 : (((@Zlength Z) (a)) = n)) (PreH19 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH20 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH21 : (FlowerCapsBounded a )) (PreH22 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) ((@replace_Znth Z) (j) (sum_2) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flower_arrangement_safety_wit_19 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) ((@replace_Znth Z) (j) (sum_2) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition flower_arrangement_safety_wit_20 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) ((@replace_Znth Z) (j) (sum_2) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flower_arrangement_safety_wit_21 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition flower_arrangement_safety_wit_22 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flower_arrangement_entail_wit_1 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (((@Zlength Z) (a)) = n)) (PreH6 : (FlowerCapsBounded a )),
  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray.full limits n a )
  **  (IntArray.undef_full dp (m + 1 ) )
|--
  EX (zeros_2: (@list Z))  (j: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (zeros_2)) = j) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerZeroPrefix zeros_2 j ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
  **  (IntArray.undef_seg dp j (m + 1 ) )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (((@Zlength Z) (a)) = n)) (PreH6 : (FlowerCapsBounded a )),
  TT && emp 
|--
  “ (FlowerZeroPrefix (@nil Z) 0 ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (((@Zlength Z) (a)) = n)) (PreH6 : (FlowerCapsBounded a )),
  (FlowerZeroPrefix (@nil Z) 0 )
.

Definition flower_arrangement_entail_wit_1_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (((@Zlength Z) (a)) = n)) (PreH6 : (FlowerCapsBounded a )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition flower_arrangement_entail_wit_2 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j <= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  (IntArray.seg dp 0 (j + 1 ) ((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg dp (j + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  (IntArray.full limits n a )
|--
  EX (zeros_3: (@list Z))  (j_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (zeros_3)) = j_2) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerZeroPrefix zeros_3 j_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j_2 zeros_3 )
  **  (IntArray.undef_seg dp j_2 (m + 1 ) )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))))) = ((j + 1 ) - 0 ))) (PreH2 : (j <= m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= j)) (PreH8 : (j <= (m + 1 ))) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : (((@Zlength Z) (zeros_2)) = j)) (PreH11 : (FlowerCapsBounded a )) (PreH12 : (FlowerZeroPrefix zeros_2 j )),
  TT && emp 
|--
  “ (FlowerZeroPrefix ((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))) (j + 1 ) ) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_2_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))))) = ((j + 1 ) - 0 ))) (PreH2 : (j <= m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= j)) (PreH8 : (j <= (m + 1 ))) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : (((@Zlength Z) (zeros_2)) = j)) (PreH11 : (FlowerCapsBounded a )) (PreH12 : (FlowerZeroPrefix zeros_2 j )),
  (FlowerZeroPrefix ((@app Z) (zeros_2) (((@cons Z) (0) ((@nil Z))))) (j + 1 ) )
.

Definition flower_arrangement_entail_wit_3 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j > m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  (IntArray.full dp j ((@replace_Znth Z) (0) (1) (zeros_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
|--
  EX (d: (@list Z))  (i: Z)  (j_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (0) (1) (zeros_2)))) = j)) (PreH2 : (j > m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= j)) (PreH8 : (j <= (m + 1 ))) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : (((@Zlength Z) (zeros_2)) = j)) (PreH11 : (FlowerCapsBounded a )) (PreH12 : (FlowerZeroPrefix zeros_2 j )),
  (IntArray.full dp j ((@replace_Znth Z) (0) (1) (zeros_2)) )
|--
  EX (d: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (0) (a)) d 0 (m + 1 ) ) ”
  &&  (IntArray.full dp (m + 1 ) d )
).

Definition flower_arrangement_entail_wit_4 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (IntArray.full limits n a )
  **  ((( &( "cap" ) )) # Int  |-> (Znth i a 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> m)
  **  (IntArray.full dp (m + 1 ) d )
|--
  EX (d_2: (@list Z))  (i_2: Z)  (cap: Z)  (j_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 100) ”
  &&  “ (cap = ((@Znth Z) (i_2) (a) (0))) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= m) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d_2)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i_2) (a)) d_2 0 (j_2 + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i_2 + 1 )) (a)) d_2 (j_2 + 1 ) (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  TT && emp 
|--
  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (m + 1 ) (m + 1 ) ) ”
  &&  “ (((@Znth Z) (i) (a) (0)) <= 100) ”
  &&  “ (0 <= ((@Znth Z) (i) (a) (0))) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_4_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (m + 1 ) (m + 1 ) )
.

Definition flower_arrangement_entail_wit_4_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (((@Znth Z) (i) (a) (0)) <= 100)
.

Definition flower_arrangement_entail_wit_4_split_goal_3 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (0 <= ((@Znth Z) (i) (a) (0)))
.

Definition flower_arrangement_entail_wit_5 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  EX (d_2: (@list Z))  (i_2: Z)  (cap_2: Z)  (j_2: Z)  (k: Z)  (sum_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= cap_2) ”
  &&  “ (cap_2 <= 100) ”
  &&  “ (cap_2 = ((@Znth Z) (i_2) (a) (0))) ”
  &&  “ (1 <= j_2) ”
  &&  “ (j_2 <= m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (cap_2 + 1 )) ”
  &&  “ (k <= (j_2 + 1 )) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 < 1000007) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d_2)) = (m + 1 )) ”
  &&  “ (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i_2) (a))) (j_2) (k)) % ( 1000007 ) )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i_2) (a)) d_2 0 (j_2 + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i_2 + 1 )) (a)) d_2 (j_2 + 1 ) (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "cap" ) )) # Int  |-> cap_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  TT && emp 
|--
  “ (((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ) < 1000007) ”
  &&  “ (0 <= ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) )) ”
  &&  “ (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) )) ”
  &&  “ (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) )) ”
  &&  “ (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) )) ”
  &&  “ (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) )) ”
  &&  “ (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) )) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_5_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ) < 1000007)
.

Definition flower_arrangement_entail_wit_5_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 <= ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_5_split_goal_3 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_5_split_goal_4 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_5_split_goal_5 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_5_split_goal_6 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_5_split_goal_7 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (0)) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_6 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "sum" ) )) # Int  |-> ((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ))
  **  (IntArray.full limits n a )
|--
  EX (d_2: (@list Z))  (i_2: Z)  (cap_2: Z)  (j_2: Z)  (k_2: Z)  (sum_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= cap_2) ”
  &&  “ (cap_2 <= 100) ”
  &&  “ (cap_2 = ((@Znth Z) (i_2) (a) (0))) ”
  &&  “ (1 <= j_2) ”
  &&  “ (j_2 <= m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= (cap_2 + 1 )) ”
  &&  “ (k_2 <= (j_2 + 1 )) ”
  &&  “ (0 <= sum_3) ”
  &&  “ (sum_3 < 1000007) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d_2)) = (m + 1 )) ”
  &&  “ (sum_3 = ((FlowerContribution (((@sublist Z) (0) (i_2) (a))) (j_2) (k_2)) % ( 1000007 ) )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i_2) (a)) d_2 0 (j_2 + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i_2 + 1 )) (a)) d_2 (j_2 + 1 ) (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "cap" ) )) # Int  |-> cap_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_3)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  TT && emp 
|--
  “ (((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ) < 1000007) ”
  &&  “ (0 <= ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) )) ”
  &&  “ (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) )) ”
  &&  “ (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) )) ”
  &&  “ (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) )) ”
  &&  “ (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) )) ”
  &&  “ (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) )) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_6_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ) < 1000007)
.

Definition flower_arrangement_entail_wit_6_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (0 <= ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_6_split_goal_3 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_6_split_goal_4 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_6_split_goal_5 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_6_split_goal_6 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_6_split_goal_7 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (((sum_2 + (Znth (j - k ) d 0) ) % ( 1000007 ) ) = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) ((k + 1 ))) % ( 1000007 ) ))
.

Definition flower_arrangement_entail_wit_7_1 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > cap)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (1 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= k)) (PreH14 : (k <= (cap + 1 ))) (PreH15 : (k <= (j + 1 ))) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 < 1000007)) (PreH18 : (((@Zlength Z) (a)) = n)) (PreH19 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH20 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH21 : (FlowerCapsBounded a )) (PreH22 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) ((@replace_Znth Z) (j) (sum_2) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> (j - 1 ))
  **  (IntArray.full limits n a )
|--
  EX (d_2: (@list Z))  (i_2: Z)  (cap_2: Z)  (j_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= cap_2) ”
  &&  “ (cap_2 <= 100) ”
  &&  “ (cap_2 = ((@Znth Z) (i_2) (a) (0))) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= m) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d_2)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i_2) (a)) d_2 0 (j_2 + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i_2 + 1 )) (a)) d_2 (j_2 + 1 ) (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "cap" ) )) # Int  |-> cap_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (sum_2) (d)))) = (m + 1 ))) (PreH2 : (k > cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  TT && emp 
|--
  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) ((j - 1 ) + 1 ) (m + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) 0 ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_7_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (sum_2) (d)))) = (m + 1 ))) (PreH2 : (k > cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) ((j - 1 ) + 1 ) (m + 1 ) )
.

Definition flower_arrangement_entail_wit_7_1_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (sum_2) (d)))) = (m + 1 ))) (PreH2 : (k > cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (FlowerDPRange ((@sublist Z) (0) (i) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) 0 ((j - 1 ) + 1 ) )
.

Definition flower_arrangement_entail_wit_7_2 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full dp (m + 1 ) ((@replace_Znth Z) (j) (sum_2) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> (j - 1 ))
  **  (IntArray.full limits n a )
|--
  EX (d_2: (@list Z))  (i_2: Z)  (cap_2: Z)  (j_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= cap_2) ”
  &&  “ (cap_2 <= 100) ”
  &&  “ (cap_2 = ((@Znth Z) (i_2) (a) (0))) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= m) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d_2)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i_2) (a)) d_2 0 (j_2 + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i_2 + 1 )) (a)) d_2 (j_2 + 1 ) (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "cap" ) )) # Int  |-> cap_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (sum_2) (d)))) = (m + 1 ))) (PreH2 : (k > j)) (PreH3 : (k <= cap)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= cap)) (PreH11 : (cap <= 100)) (PreH12 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH13 : (1 <= j)) (PreH14 : (j <= m)) (PreH15 : (0 <= k)) (PreH16 : (k <= (cap + 1 ))) (PreH17 : (k <= (j + 1 ))) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 < 1000007)) (PreH20 : (((@Zlength Z) (a)) = n)) (PreH21 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH22 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH23 : (FlowerCapsBounded a )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH25 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  TT && emp 
|--
  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) ((j - 1 ) + 1 ) (m + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) 0 ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_7_2_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (sum_2) (d)))) = (m + 1 ))) (PreH2 : (k > j)) (PreH3 : (k <= cap)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= cap)) (PreH11 : (cap <= 100)) (PreH12 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH13 : (1 <= j)) (PreH14 : (j <= m)) (PreH15 : (0 <= k)) (PreH16 : (k <= (cap + 1 ))) (PreH17 : (k <= (j + 1 ))) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 < 1000007)) (PreH20 : (((@Zlength Z) (a)) = n)) (PreH21 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH22 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH23 : (FlowerCapsBounded a )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH25 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) ((j - 1 ) + 1 ) (m + 1 ) )
.

Definition flower_arrangement_entail_wit_7_2_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (sum_2) (d)))) = (m + 1 ))) (PreH2 : (k > j)) (PreH3 : (k <= cap)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= cap)) (PreH11 : (cap <= 100)) (PreH12 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH13 : (1 <= j)) (PreH14 : (j <= m)) (PreH15 : (0 <= k)) (PreH16 : (k <= (cap + 1 ))) (PreH17 : (k <= (j + 1 ))) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 < 1000007)) (PreH20 : (((@Zlength Z) (a)) = n)) (PreH21 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH22 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH23 : (FlowerCapsBounded a )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH25 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (FlowerDPRange ((@sublist Z) (0) (i) (a)) ((@replace_Znth Z) (j) (sum_2) (d)) 0 ((j - 1 ) + 1 ) )
.

Definition flower_arrangement_entail_wit_8 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  EX (d_2: (@list Z))  (i_2: Z)  (j_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d_2)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i_2) (a)) d_2 0 (m + 1 ) ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "limits" ) )) # Ptr  |-> limits)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  TT && emp 
|--
  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d 0 (m + 1 ) ) ”
  &&  emp
).

Definition flower_arrangement_entail_wit_8_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (0 <= j)) (PreH12 : (j <= m)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH15 : (FlowerCapsBounded a )) (PreH16 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH17 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d 0 (m + 1 ) )
.

Definition flower_arrangement_return_wit_1 :=
(
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (IntArray.full dp (m + 1 ) d )
  **  (IntArray.full limits n a )
|--
  EX (d_2: (@list Z)) ,
  “ ((Znth m d 0) = ((FlowerCount (a) (m)) % ( 1000007 ) )) ”
  &&  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d_2 )
) \/
(
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  TT && emp 
|--
  “ ((Znth m d 0) = ((FlowerCount (a) (m)) % ( 1000007 ) )) ”
  &&  emp
).

Definition flower_arrangement_return_wit_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  ((Znth m d 0) = ((FlowerCount (a) (m)) % ( 1000007 ) ))
.

Definition flower_arrangement_partial_solve_wit_1 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j <= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
  **  (IntArray.undef_seg dp j (m + 1 ) )
|--
  “ (j <= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (zeros_2)) = j) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerZeroPrefix zeros_2 j ) ”
  &&  (((dp + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg dp (j + 1 ) (m + 1 ) )
  **  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
.

Definition flower_arrangement_partial_solve_wit_2 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (zeros_2: (@list Z)) (j: Z)  (PreH1 : (j > m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= j)) (PreH7 : (j <= (m + 1 ))) (PreH8 : (((@Zlength Z) (a)) = n)) (PreH9 : (((@Zlength Z) (zeros_2)) = j)) (PreH10 : (FlowerCapsBounded a )) (PreH11 : (FlowerZeroPrefix zeros_2 j )),
  (IntArray.full limits n a )
  **  (IntArray.seg dp 0 j zeros_2 )
  **  (IntArray.undef_seg dp j (m + 1 ) )
|--
  “ (j > m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (zeros_2)) = j) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerZeroPrefix zeros_2 j ) ”
  &&  (((dp + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp 0 0 j zeros_2 )
  **  (IntArray.full limits n a )
.

Definition flower_arrangement_partial_solve_wit_3 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) ) ”
  &&  (((limits + (i * sizeof(INT)))) # Int  |-> (Znth i a 0))
  **  (IntArray.missing_i limits i 0 n a )
  **  (IntArray.full dp (m + 1 ) d )
.

Definition flower_arrangement_partial_solve_wit_4 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k <= j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (k <= j) ”
  &&  “ (k <= cap) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 100) ”
  &&  “ (cap = ((@Znth Z) (i) (a) (0))) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (cap + 1 )) ”
  &&  “ (k <= (j + 1 )) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 < 1000007) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) ) ”
  &&  (((dp + ((j - k ) * sizeof(INT)))) # Int  |-> (Znth (j - k ) d 0))
  **  (IntArray.missing_i dp (j - k ) 0 (m + 1 ) d )
  **  (IntArray.full limits n a )
.

Definition flower_arrangement_partial_solve_wit_5 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > cap)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 100)) (PreH10 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH11 : (1 <= j)) (PreH12 : (j <= m)) (PreH13 : (0 <= k)) (PreH14 : (k <= (cap + 1 ))) (PreH15 : (k <= (j + 1 ))) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 < 1000007)) (PreH18 : (((@Zlength Z) (a)) = n)) (PreH19 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH20 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH21 : (FlowerCapsBounded a )) (PreH22 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (k > cap) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 100) ”
  &&  “ (cap = ((@Znth Z) (i) (a) (0))) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (cap + 1 )) ”
  &&  “ (k <= (j + 1 )) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 < 1000007) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) ) ”
  &&  (((dp + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp j 0 (m + 1 ) d )
  **  (IntArray.full limits n a )
.

Definition flower_arrangement_partial_solve_wit_6 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (cap: Z) (j: Z) (k: Z) (sum_2: Z)  (PreH1 : (k > j)) (PreH2 : (k <= cap)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= cap)) (PreH10 : (cap <= 100)) (PreH11 : (cap = ((@Znth Z) (i) (a) (0)))) (PreH12 : (1 <= j)) (PreH13 : (j <= m)) (PreH14 : (0 <= k)) (PreH15 : (k <= (cap + 1 ))) (PreH16 : (k <= (j + 1 ))) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 < 1000007)) (PreH19 : (((@Zlength Z) (a)) = n)) (PreH20 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH21 : (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) ))) (PreH22 : (FlowerCapsBounded a )) (PreH23 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) )) (PreH24 : (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) )),
  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (k > j) ”
  &&  “ (k <= cap) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 100) ”
  &&  “ (cap = ((@Znth Z) (i) (a) (0))) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (cap + 1 )) ”
  &&  “ (k <= (j + 1 )) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 < 1000007) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (sum_2 = ((FlowerContribution (((@sublist Z) (0) (i) (a))) (j) (k)) % ( 1000007 ) )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (j + 1 ) ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) ((i + 1 )) (a)) d (j + 1 ) (m + 1 ) ) ”
  &&  (((dp + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp j 0 (m + 1 ) d )
  **  (IntArray.full limits n a )
.

Definition flower_arrangement_partial_solve_wit_7 :=
forall (a: (@list Z)) (n: Z) (m: Z) (limits: Z) (dp: Z) (d: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (m + 1 ))) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (d)) = (m + 1 ))) (PreH12 : (FlowerCapsBounded a )) (PreH13 : (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) )),
  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )
|--
  “ (i >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (m + 1 )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (d)) = (m + 1 )) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  “ (FlowerDPRange ((@sublist Z) (0) (i) (a)) d 0 (m + 1 ) ) ”
  &&  (((dp + (m * sizeof(INT)))) # Int  |-> (Znth m d 0))
  **  (IntArray.missing_i dp m 0 (m + 1 ) d )
  **  (IntArray.full limits n a )
.

Module Type VC_Correct.


Axiom proof_of_flower_arrangement_safety_wit_1 : flower_arrangement_safety_wit_1.
Axiom proof_of_flower_arrangement_safety_wit_2 : flower_arrangement_safety_wit_2.
Axiom proof_of_flower_arrangement_safety_wit_3 : flower_arrangement_safety_wit_3.
Axiom proof_of_flower_arrangement_safety_wit_4 : flower_arrangement_safety_wit_4.
Axiom proof_of_flower_arrangement_safety_wit_5 : flower_arrangement_safety_wit_5.
Axiom proof_of_flower_arrangement_safety_wit_6 : flower_arrangement_safety_wit_6.
Axiom proof_of_flower_arrangement_safety_wit_7 : flower_arrangement_safety_wit_7.
Axiom proof_of_flower_arrangement_safety_wit_8 : flower_arrangement_safety_wit_8.
Axiom proof_of_flower_arrangement_safety_wit_9 : flower_arrangement_safety_wit_9.
Axiom proof_of_flower_arrangement_safety_wit_10 : flower_arrangement_safety_wit_10.
Axiom proof_of_flower_arrangement_safety_wit_11 : flower_arrangement_safety_wit_11.
Axiom proof_of_flower_arrangement_safety_wit_12 : flower_arrangement_safety_wit_12.
Axiom proof_of_flower_arrangement_safety_wit_13 : flower_arrangement_safety_wit_13.
Axiom proof_of_flower_arrangement_safety_wit_14 : flower_arrangement_safety_wit_14.
Axiom proof_of_flower_arrangement_safety_wit_15 : flower_arrangement_safety_wit_15.
Axiom proof_of_flower_arrangement_safety_wit_16 : flower_arrangement_safety_wit_16.
Axiom proof_of_flower_arrangement_safety_wit_17 : flower_arrangement_safety_wit_17.
Axiom proof_of_flower_arrangement_safety_wit_18 : flower_arrangement_safety_wit_18.
Axiom proof_of_flower_arrangement_safety_wit_19 : flower_arrangement_safety_wit_19.
Axiom proof_of_flower_arrangement_safety_wit_20 : flower_arrangement_safety_wit_20.
Axiom proof_of_flower_arrangement_safety_wit_21 : flower_arrangement_safety_wit_21.
Axiom proof_of_flower_arrangement_safety_wit_22 : flower_arrangement_safety_wit_22.
Axiom proof_of_flower_arrangement_entail_wit_1 : flower_arrangement_entail_wit_1.
Axiom proof_of_flower_arrangement_entail_wit_2 : flower_arrangement_entail_wit_2.
Axiom proof_of_flower_arrangement_entail_wit_3 : flower_arrangement_entail_wit_3.
Axiom proof_of_flower_arrangement_entail_wit_4 : flower_arrangement_entail_wit_4.
Axiom proof_of_flower_arrangement_entail_wit_5 : flower_arrangement_entail_wit_5.
Axiom proof_of_flower_arrangement_entail_wit_6 : flower_arrangement_entail_wit_6.
Axiom proof_of_flower_arrangement_entail_wit_7_1 : flower_arrangement_entail_wit_7_1.
Axiom proof_of_flower_arrangement_entail_wit_7_2 : flower_arrangement_entail_wit_7_2.
Axiom proof_of_flower_arrangement_entail_wit_8 : flower_arrangement_entail_wit_8.
Axiom proof_of_flower_arrangement_return_wit_1 : flower_arrangement_return_wit_1.
Axiom proof_of_flower_arrangement_partial_solve_wit_1 : flower_arrangement_partial_solve_wit_1.
Axiom proof_of_flower_arrangement_partial_solve_wit_2 : flower_arrangement_partial_solve_wit_2.
Axiom proof_of_flower_arrangement_partial_solve_wit_3 : flower_arrangement_partial_solve_wit_3.
Axiom proof_of_flower_arrangement_partial_solve_wit_4 : flower_arrangement_partial_solve_wit_4.
Axiom proof_of_flower_arrangement_partial_solve_wit_5 : flower_arrangement_partial_solve_wit_5.
Axiom proof_of_flower_arrangement_partial_solve_wit_6 : flower_arrangement_partial_solve_wit_6.
Axiom proof_of_flower_arrangement_partial_solve_wit_7 : flower_arrangement_partial_solve_wit_7.

End VC_Correct.
