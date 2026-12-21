From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5016 Require Import dragon_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5016 Require Import dragon_c_program_spec.
Import dragon_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5016.dragon_lib.
Local Open Scope sac_scope.

(*----- Function llabs -----*)

Definition llabs_safety_wit_1 :=
forall (x: Z)  (PreH1 : ((-INT64_MAX) <= x)) (PreH2 : (x <= INT64_MAX)),
  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition llabs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (x <> (INT64_MIN)) ”
.

Definition llabs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition llabs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  (x = (Zabs (x)))
.

Definition llabs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition llabs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-INT64_MAX) <= x)) (PreH3 : (x <= INT64_MAX)),
  ((-x) = (Zabs (x)))
.

(*----- Function choose_camp -----*)

Definition choose_camp_safety_wit_1 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 < middle)) (PreH4 : (middle < n)) (PreH5 : (1 <= first)) (PreH6 : (first <= n)) (PreH7 : (1 <= reinforcement)) (PreH8 : (reinforcement <= 1000000000)) (PreH9 : (1 <= available)) (PreH10 : (available <= 1000000000)) (PreH11 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))),
  ((( &( "balance" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((reinforcement * (middle - first ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (reinforcement * (middle - first ) )) ”
.

Definition choose_camp_safety_wit_2 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 < middle)) (PreH4 : (middle < n)) (PreH5 : (1 <= first)) (PreH6 : (first <= n)) (PreH7 : (1 <= reinforcement)) (PreH8 : (reinforcement <= 1000000000)) (PreH9 : (1 <= available)) (PreH10 : (available <= 1000000000)) (PreH11 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))),
  ((( &( "balance" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((middle - first ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (middle - first )) ”
.

Definition choose_camp_safety_wit_3 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 < middle)) (PreH4 : (middle < n)) (PreH5 : (1 <= first)) (PreH6 : (first <= n)) (PreH7 : (1 <= reinforcement)) (PreH8 : (reinforcement <= 1000000000)) (PreH9 : (1 <= available)) (PreH10 : (available <= 1000000000)) (PreH11 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "balance" ) )) # Int64  |-> (reinforcement * (middle - first ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choose_camp_safety_wit_4 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i s 0) * (middle - i ) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choose_camp_safety_wit_5 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i s 0) * (middle - i ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choose_camp_safety_wit_6 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (balance + ((Znth i s 0) * (middle - i ) ) )) ”
) \/
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (balance + ((Znth i s 0) * (middle - i ) ) )) ”
).

Definition choose_camp_safety_wit_6_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) <= INT64_MAX) ”
.

Definition choose_camp_safety_wit_6_split_goal_2 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ ((INT64_MIN) <= (balance + ((Znth i s 0) * (middle - i ) ) )) ”
.

Definition choose_camp_safety_wit_7 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ (((Znth i s 0) * (middle - i ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i s 0) * (middle - i ) )) ”
) \/
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ (((Znth i s 0) * (middle - i ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i s 0) * (middle - i ) )) ”
).

Definition choose_camp_safety_wit_7_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ (((Znth i s 0) * (middle - i ) ) <= INT64_MAX) ”
.

Definition choose_camp_safety_wit_7_split_goal_2 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ ((INT64_MIN) <= ((Znth i s 0) * (middle - i ) )) ”
.

Definition choose_camp_safety_wit_8 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
|--
  “ ((middle - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (middle - i )) ”
.

Definition choose_camp_safety_wit_9 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choose_camp_safety_wit_10 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((balance + (available * (middle - 1 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (balance + (available * (middle - 1 ) ) )) ”
.

Definition choose_camp_safety_wit_11 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((available * (middle - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (available * (middle - 1 ) )) ”
.

Definition choose_camp_safety_wit_12 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((middle - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (middle - 1 )) ”
.

Definition choose_camp_safety_wit_13 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choose_camp_safety_wit_14 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int64  |-> retval)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition choose_camp_safety_wit_15 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "difference" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((balance + (available * (middle - i ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (balance + (available * (middle - i ) ) )) ”
.

Definition choose_camp_safety_wit_16 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "difference" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((available * (middle - i ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (available * (middle - i ) )) ”
.

Definition choose_camp_safety_wit_17 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "difference" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((middle - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (middle - i )) ”
.

Definition choose_camp_safety_wit_18 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> retval)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choose_camp_safety_wit_19 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> retval)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choose_camp_safety_wit_20 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choose_camp_safety_wit_21 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "soldiers" ) )) # Ptr  |-> soldiers)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "reinforcement" ) )) # Int64  |-> reinforcement)
  **  ((( &( "available" ) )) # Int64  |-> available)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choose_camp_entail_wit_1 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 < middle)) (PreH4 : (middle < n)) (PreH5 : (1 <= first)) (PreH6 : (first <= n)) (PreH7 : (1 <= reinforcement)) (PreH8 : (reinforcement <= 1000000000)) (PreH9 : (1 <= available)) (PreH10 : (available <= 1000000000)) (PreH11 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000))) ”
  &&  “ ((reinforcement * (middle - first ) ) = (PartialBalance (s) (middle) (first) (reinforcement) (1))) ”
  &&  “ ((-5000100000000000000) <= (reinforcement * (middle - first ) )) ”
  &&  “ ((reinforcement * (middle - first ) ) <= 5000100000000000000) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
) \/
(
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 < middle)) (PreH4 : (middle < n)) (PreH5 : (1 <= first)) (PreH6 : (first <= n)) (PreH7 : (1 <= reinforcement)) (PreH8 : (reinforcement <= 1000000000)) (PreH9 : (1 <= available)) (PreH10 : (available <= 1000000000)) (PreH11 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))),
  TT && emp 
|--
  “ ((reinforcement * (middle - first ) ) = (PartialBalance (s) (middle) (first) (reinforcement) (1))) ”
  &&  emp
).

Definition choose_camp_entail_wit_1_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 < middle)) (PreH4 : (middle < n)) (PreH5 : (1 <= first)) (PreH6 : (first <= n)) (PreH7 : (1 <= reinforcement)) (PreH8 : (reinforcement <= 1000000000)) (PreH9 : (1 <= available)) (PreH10 : (available <= 1000000000)) (PreH11 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))),
  ((reinforcement * (middle - first ) ) = (PartialBalance (s) (middle) (first) (reinforcement) (1)))
.

Definition choose_camp_entail_wit_2 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000))) ”
  &&  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) = (PartialBalance (s) (middle) (first) (reinforcement) ((i + 1 )))) ”
  &&  “ ((-5000100000000000000) <= (balance + ((Znth i s 0) * (middle - i ) ) )) ”
  &&  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) <= 5000100000000000000) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
) \/
(
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  TT && emp 
|--
  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) <= 5000100000000000000) ”
  &&  “ ((-5000100000000000000) <= (balance + ((Znth i s 0) * (middle - i ) ) )) ”
  &&  “ ((balance + ((Znth i s 0) * (middle - i ) ) ) = (PartialBalance (s) (middle) (first) (reinforcement) ((i + 1 )))) ”
  &&  emp
).

Definition choose_camp_entail_wit_2_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((balance + ((Znth i s 0) * (middle - i ) ) ) <= 5000100000000000000)
.

Definition choose_camp_entail_wit_2_split_goal_2 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((-5000100000000000000) <= (balance + ((Znth i s 0) * (middle - i ) ) ))
.

Definition choose_camp_entail_wit_2_split_goal_3 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  ((balance + ((Znth i s 0) * (middle - i ) ) ) = (PartialBalance (s) (middle) (first) (reinforcement) ((i + 1 ))))
.

Definition choose_camp_entail_wit_3 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 < 2) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 )))) ”
  &&  “ ((-5000100000000000000) <= balance) ”
  &&  “ (balance <= 5000100000000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 5000200000000000000) ”
  &&  “ (retval = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (1))) ”
  &&  “ (LeastGapCamp s n middle first reinforcement available (2 - 1 ) 1 ) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
) \/
(
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  TT && emp 
|--
  “ (LeastGapCamp s n middle first reinforcement available (2 - 1 ) 1 ) ”
  &&  “ (retval = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (1))) ”
  &&  “ (retval <= 5000200000000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 )))) ”
  &&  emp
).

Definition choose_camp_entail_wit_3_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  (LeastGapCamp s n middle first reinforcement available (2 - 1 ) 1 )
.

Definition choose_camp_entail_wit_3_split_goal_2 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  (retval = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (1)))
.

Definition choose_camp_entail_wit_3_split_goal_3 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  (retval <= 5000200000000000000)
.

Definition choose_camp_entail_wit_3_split_goal_4 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  (0 <= retval)
.

Definition choose_camp_entail_wit_3_split_goal_5 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((balance + (available * (middle - 1 ) ) ))))) (PreH2 : (i > n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 < middle)) (PreH6 : (middle < n)) (PreH7 : (1 <= first)) (PreH8 : (first <= n)) (PreH9 : (1 <= reinforcement)) (PreH10 : (reinforcement <= 1000000000)) (PreH11 : (1 <= available)) (PreH12 : (available <= 1000000000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1 ))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)),
  (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))
.

Definition choose_camp_entail_wit_4_1 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 )))) ”
  &&  “ ((-5000100000000000000) <= balance) ”
  &&  “ (balance <= 5000100000000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 5000200000000000000) ”
  &&  “ (retval = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (i))) ”
  &&  “ (LeastGapCamp s n middle first reinforcement available ((i + 1 ) - 1 ) i ) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
) \/
(
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  TT && emp 
|--
  “ (LeastGapCamp s n middle first reinforcement available ((i + 1 ) - 1 ) i ) ”
  &&  “ (retval = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (i))) ”
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition choose_camp_entail_wit_4_1_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (LeastGapCamp s n middle first reinforcement available ((i + 1 ) - 1 ) i )
.

Definition choose_camp_entail_wit_4_1_split_goal_2 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (retval = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (i)))
.

Definition choose_camp_entail_wit_4_1_split_goal_3 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (0 <= retval)
.

Definition choose_camp_entail_wit_4_2 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer < (i + 1 )) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 )))) ”
  &&  “ ((-5000100000000000000) <= balance) ”
  &&  “ (balance <= 5000100000000000000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 5000200000000000000) ”
  &&  “ (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer))) ”
  &&  “ (LeastGapCamp s n middle first reinforcement available ((i + 1 ) - 1 ) answer ) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
) \/
(
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  TT && emp 
|--
  “ (LeastGapCamp s n middle first reinforcement available ((i + 1 ) - 1 ) answer ) ”
  &&  emp
).

Definition choose_camp_entail_wit_4_2_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (retval = (Zabs ((balance + (available * (middle - i ) ) ))))) (PreH3 : (i <= n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 < middle)) (PreH7 : (middle < n)) (PreH8 : (1 <= first)) (PreH9 : (first <= n)) (PreH10 : (1 <= reinforcement)) (PreH11 : (reinforcement <= 1000000000)) (PreH12 : (1 <= available)) (PreH13 : (available <= 1000000000)) (PreH14 : (2 <= i)) (PreH15 : (i <= (n + 1 ))) (PreH16 : (1 <= answer)) (PreH17 : (answer < i)) (PreH18 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH19 : ((-5000100000000000000) <= balance)) (PreH20 : (balance <= 5000100000000000000)) (PreH21 : (0 <= best)) (PreH22 : (best <= 5000200000000000000)) (PreH23 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH24 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (LeastGapCamp s n middle first reinforcement available ((i + 1 ) - 1 ) answer )
.

Definition choose_camp_return_wit_1 :=
(
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (LeastGapCamp s n middle first reinforcement available n answer ) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
) \/
(
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  TT && emp 
|--
  “ (LeastGapCamp s n middle first reinforcement available n answer ) ”
  &&  emp
).

Definition choose_camp_return_wit_1_split_goal_1 :=
forall (s: (@list Z)) (n: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (LeastGapCamp s n middle first reinforcement available n answer )
.

Definition choose_camp_partial_solve_wit_1 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ (i <= n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000))) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i))) ”
  &&  “ ((-5000100000000000000) <= balance) ”
  &&  “ (balance <= 5000100000000000000) ”
  &&  (((soldiers + (i * sizeof(INT64)))) # Int64  |-> (Znth i s 0))
  **  (Int64Array.missing_i soldiers i 0 (n + 1 ) s )
.

Definition choose_camp_partial_solve_wit_2 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (balance: Z)  (PreH1 : (i > n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000)))) (PreH15 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i)))) (PreH16 : ((-5000100000000000000) <= balance)) (PreH17 : (balance <= 5000100000000000000)),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((-INT64_MAX) <= (balance + (available * (middle - 1 ) ) )) ”
  &&  “ ((balance + (available * (middle - 1 ) ) ) <= INT64_MAX) ”
  &&  “ (i > n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000))) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) (i))) ”
  &&  “ ((-5000100000000000000) <= balance) ”
  &&  “ (balance <= 5000100000000000000) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
.

Definition choose_camp_partial_solve_wit_3 :=
forall (s: (@list Z)) (n: Z) (soldiers: Z) (middle: Z) (first: Z) (reinforcement: Z) (available: Z) (i: Z) (answer: Z) (balance: Z) (best: Z)  (PreH1 : (i <= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 < middle)) (PreH5 : (middle < n)) (PreH6 : (1 <= first)) (PreH7 : (first <= n)) (PreH8 : (1 <= reinforcement)) (PreH9 : (reinforcement <= 1000000000)) (PreH10 : (1 <= available)) (PreH11 : (available <= 1000000000)) (PreH12 : (2 <= i)) (PreH13 : (i <= (n + 1 ))) (PreH14 : (1 <= answer)) (PreH15 : (answer < i)) (PreH16 : (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 ))))) (PreH17 : ((-5000100000000000000) <= balance)) (PreH18 : (balance <= 5000100000000000000)) (PreH19 : (0 <= best)) (PreH20 : (best <= 5000200000000000000)) (PreH21 : (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer)))) (PreH22 : (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer )),
  (Int64Array.full soldiers (n + 1 ) s )
|--
  “ ((-INT64_MAX) <= (balance + (available * (middle - i ) ) )) ”
  &&  “ ((balance + (available * (middle - i ) ) ) <= INT64_MAX) ”
  &&  “ (i <= n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer < i) ”
  &&  “ (balance = (PartialBalance (s) (middle) (first) (reinforcement) ((n + 1 )))) ”
  &&  “ ((-5000100000000000000) <= balance) ”
  &&  “ (balance <= 5000100000000000000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 5000200000000000000) ”
  &&  “ (best = (MoraleGap (s) (n) (middle) (first) (reinforcement) (available) (answer))) ”
  &&  “ (LeastGapCamp s n middle first reinforcement available (i - 1 ) answer ) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )
.

Module Type VC_Correct.


Axiom proof_of_llabs_safety_wit_1 : llabs_safety_wit_1.
Axiom proof_of_llabs_safety_wit_2 : llabs_safety_wit_2.
Axiom proof_of_llabs_return_wit_1 : llabs_return_wit_1.
Axiom proof_of_llabs_return_wit_2 : llabs_return_wit_2.
Axiom proof_of_choose_camp_safety_wit_1 : choose_camp_safety_wit_1.
Axiom proof_of_choose_camp_safety_wit_2 : choose_camp_safety_wit_2.
Axiom proof_of_choose_camp_safety_wit_3 : choose_camp_safety_wit_3.
Axiom proof_of_choose_camp_safety_wit_4 : choose_camp_safety_wit_4.
Axiom proof_of_choose_camp_safety_wit_5 : choose_camp_safety_wit_5.
Axiom proof_of_choose_camp_safety_wit_6 : choose_camp_safety_wit_6.
Axiom proof_of_choose_camp_safety_wit_7 : choose_camp_safety_wit_7.
Axiom proof_of_choose_camp_safety_wit_8 : choose_camp_safety_wit_8.
Axiom proof_of_choose_camp_safety_wit_9 : choose_camp_safety_wit_9.
Axiom proof_of_choose_camp_safety_wit_10 : choose_camp_safety_wit_10.
Axiom proof_of_choose_camp_safety_wit_11 : choose_camp_safety_wit_11.
Axiom proof_of_choose_camp_safety_wit_12 : choose_camp_safety_wit_12.
Axiom proof_of_choose_camp_safety_wit_13 : choose_camp_safety_wit_13.
Axiom proof_of_choose_camp_safety_wit_14 : choose_camp_safety_wit_14.
Axiom proof_of_choose_camp_safety_wit_15 : choose_camp_safety_wit_15.
Axiom proof_of_choose_camp_safety_wit_16 : choose_camp_safety_wit_16.
Axiom proof_of_choose_camp_safety_wit_17 : choose_camp_safety_wit_17.
Axiom proof_of_choose_camp_safety_wit_18 : choose_camp_safety_wit_18.
Axiom proof_of_choose_camp_safety_wit_19 : choose_camp_safety_wit_19.
Axiom proof_of_choose_camp_safety_wit_20 : choose_camp_safety_wit_20.
Axiom proof_of_choose_camp_safety_wit_21 : choose_camp_safety_wit_21.
Axiom proof_of_choose_camp_entail_wit_1 : choose_camp_entail_wit_1.
Axiom proof_of_choose_camp_entail_wit_2 : choose_camp_entail_wit_2.
Axiom proof_of_choose_camp_entail_wit_3 : choose_camp_entail_wit_3.
Axiom proof_of_choose_camp_entail_wit_4_1 : choose_camp_entail_wit_4_1.
Axiom proof_of_choose_camp_entail_wit_4_2 : choose_camp_entail_wit_4_2.
Axiom proof_of_choose_camp_return_wit_1 : choose_camp_return_wit_1.
Axiom proof_of_choose_camp_partial_solve_wit_1 : choose_camp_partial_solve_wit_1.
Axiom proof_of_choose_camp_partial_solve_wit_2 : choose_camp_partial_solve_wit_2.
Axiom proof_of_choose_camp_partial_solve_wit_3 : choose_camp_partial_solve_wit_3.

End VC_Correct.
