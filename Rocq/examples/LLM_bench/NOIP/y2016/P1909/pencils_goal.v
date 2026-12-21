From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1909 Require Import pencils_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1909 Require Import pencils_c_program_spec.
Import pencils_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1909.pencils_lib.
Local Open Scope sac_scope.

(*----- Function package_cost -----*)

Definition package_cost_safety_wit_1 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ ((((n + quantity ) - 1 ) <> (INT_MIN)) \/ (quantity <> (-1))) ”
  &&  “ (quantity <> 0) ”
.

Definition package_cost_safety_wit_2 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ (((n + quantity ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n + quantity ) - 1 )) ”
.

Definition package_cost_safety_wit_3 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ ((n + quantity ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + quantity )) ”
.

Definition package_cost_safety_wit_4 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition package_cost_safety_wit_5 :=
(
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |-> (((n + quantity ) - 1 ) ÷ quantity ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ (((((n + quantity ) - 1 ) ÷ quantity ) * price ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((n + quantity ) - 1 ) ÷ quantity ) * price )) ”
) \/
(
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |-> (((n + quantity ) - 1 ) ÷ quantity ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ (((((n + quantity ) - 1 ) ÷ quantity ) * price ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((n + quantity ) - 1 ) ÷ quantity ) * price )) ”
).

Definition package_cost_safety_wit_5_split_goal_1 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |-> (((n + quantity ) - 1 ) ÷ quantity ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ (((((n + quantity ) - 1 ) ÷ quantity ) * price ) <= INT_MAX) ”
.

Definition package_cost_safety_wit_5_split_goal_2 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  ((( &( "packs" ) )) # Int  |-> (((n + quantity ) - 1 ) ÷ quantity ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "quantity" ) )) # Int  |-> quantity)
  **  ((( &( "price" ) )) # Int  |-> price)
|--
  “ ((INT_MIN) <= ((((n + quantity ) - 1 ) ÷ quantity ) * price )) ”
.

Definition package_cost_return_wit_1 :=
(
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  TT && emp 
|--
  “ (PackageMinimum n quantity price ((((n + quantity ) - 1 ) ÷ quantity ) * price ) ) ”
  &&  emp
) \/
(
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  TT && emp 
|--
  “ (PackageMinimum n quantity price ((((n + quantity ) - 1 ) ÷ quantity ) * price ) ) ”
  &&  emp
).

Definition package_cost_return_wit_1_split_goal_1 :=
forall (n: Z) (quantity: Z) (price: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= quantity)) (PreH4 : (quantity <= 10000)) (PreH5 : (1 <= price)) (PreH6 : (price <= 10000)),
  (PackageMinimum n quantity price ((((n + quantity ) - 1 ) ÷ quantity ) * price ) )
.

(*----- Function buy_pencils -----*)

Definition buy_pencils_return_wit_1 :=
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < retval_2)) (PreH2 : (retval_2 < retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_3 ) ”
  &&  emp
) \/
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < retval_2)) (PreH2 : (retval_2 < retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_3 ) ”
  &&  emp
).

Definition buy_pencils_return_wit_1_split_goal_1 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < retval_2)) (PreH2 : (retval_2 < retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_3 )
.

Definition buy_pencils_return_wit_2 :=
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < retval)) (PreH2 : (retval_2 >= retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_3 ) ”
  &&  emp
) \/
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < retval)) (PreH2 : (retval_2 >= retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_3 ) ”
  &&  emp
).

Definition buy_pencils_return_wit_2_split_goal_1 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < retval)) (PreH2 : (retval_2 >= retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_3 )
.

Definition buy_pencils_return_wit_3 :=
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= retval_2)) (PreH2 : (retval_2 < retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_2 ) ”
  &&  emp
) \/
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= retval_2)) (PreH2 : (retval_2 < retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_2 ) ”
  &&  emp
).

Definition buy_pencils_return_wit_3_split_goal_1 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= retval_2)) (PreH2 : (retval_2 < retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  (BuyingPencils n q1 p1 q2 p2 q3 p3 retval_2 )
.

Definition buy_pencils_return_wit_4 :=
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= retval)) (PreH2 : (retval_2 >= retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval ) ”
  &&  emp
) \/
(
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= retval)) (PreH2 : (retval_2 >= retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  TT && emp 
|--
  “ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval ) ”
  &&  emp
).

Definition buy_pencils_return_wit_4_split_goal_1 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= retval)) (PreH2 : (retval_2 >= retval)) (PreH3 : (PackageMinimum n q3 p3 retval_3 )) (PreH4 : (PackageMinimum n q2 p2 retval_2 )) (PreH5 : (PackageMinimum n q1 p1 retval )) (PreH6 : (1 <= n)) (PreH7 : (n <= 10000)) (PreH8 : (1 <= q1)) (PreH9 : (q1 <= 10000)) (PreH10 : (1 <= p1)) (PreH11 : (p1 <= 10000)) (PreH12 : (1 <= q2)) (PreH13 : (q2 <= 10000)) (PreH14 : (1 <= p2)) (PreH15 : (p2 <= 10000)) (PreH16 : (1 <= q3)) (PreH17 : (q3 <= 10000)) (PreH18 : (1 <= p3)) (PreH19 : (p3 <= 10000)),
  (BuyingPencils n q1 p1 q2 p2 q3 p3 retval )
.

Definition buy_pencils_partial_solve_wit_1 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= q1)) (PreH4 : (q1 <= 10000)) (PreH5 : (1 <= p1)) (PreH6 : (p1 <= 10000)) (PreH7 : (1 <= q2)) (PreH8 : (q2 <= 10000)) (PreH9 : (1 <= p2)) (PreH10 : (p2 <= 10000)) (PreH11 : (1 <= q3)) (PreH12 : (q3 <= 10000)) (PreH13 : (1 <= p3)) (PreH14 : (p3 <= 10000)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q1) ”
  &&  “ (q1 <= 10000) ”
  &&  “ (1 <= p1) ”
  &&  “ (p1 <= 10000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q1) ”
  &&  “ (q1 <= 10000) ”
  &&  “ (1 <= p1) ”
  &&  “ (p1 <= 10000) ”
  &&  “ (1 <= q2) ”
  &&  “ (q2 <= 10000) ”
  &&  “ (1 <= p2) ”
  &&  “ (p2 <= 10000) ”
  &&  “ (1 <= q3) ”
  &&  “ (q3 <= 10000) ”
  &&  “ (1 <= p3) ”
  &&  “ (p3 <= 10000) ”
  &&  emp
.

Definition buy_pencils_partial_solve_wit_2 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z)  (PreH1 : (PackageMinimum n q1 p1 retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= q1)) (PreH5 : (q1 <= 10000)) (PreH6 : (1 <= p1)) (PreH7 : (p1 <= 10000)) (PreH8 : (1 <= q2)) (PreH9 : (q2 <= 10000)) (PreH10 : (1 <= p2)) (PreH11 : (p2 <= 10000)) (PreH12 : (1 <= q3)) (PreH13 : (q3 <= 10000)) (PreH14 : (1 <= p3)) (PreH15 : (p3 <= 10000)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q2) ”
  &&  “ (q2 <= 10000) ”
  &&  “ (1 <= p2) ”
  &&  “ (p2 <= 10000) ”
  &&  “ (PackageMinimum n q1 p1 retval ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q1) ”
  &&  “ (q1 <= 10000) ”
  &&  “ (1 <= p1) ”
  &&  “ (p1 <= 10000) ”
  &&  “ (1 <= q2) ”
  &&  “ (q2 <= 10000) ”
  &&  “ (1 <= p2) ”
  &&  “ (p2 <= 10000) ”
  &&  “ (1 <= q3) ”
  &&  “ (q3 <= 10000) ”
  &&  “ (1 <= p3) ”
  &&  “ (p3 <= 10000) ”
  &&  emp
.

Definition buy_pencils_partial_solve_wit_3 :=
forall (n: Z) (q1: Z) (p1: Z) (q2: Z) (p2: Z) (q3: Z) (p3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PackageMinimum n q2 p2 retval_2 )) (PreH2 : (PackageMinimum n q1 p1 retval )) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= q1)) (PreH6 : (q1 <= 10000)) (PreH7 : (1 <= p1)) (PreH8 : (p1 <= 10000)) (PreH9 : (1 <= q2)) (PreH10 : (q2 <= 10000)) (PreH11 : (1 <= p2)) (PreH12 : (p2 <= 10000)) (PreH13 : (1 <= q3)) (PreH14 : (q3 <= 10000)) (PreH15 : (1 <= p3)) (PreH16 : (p3 <= 10000)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q3) ”
  &&  “ (q3 <= 10000) ”
  &&  “ (1 <= p3) ”
  &&  “ (p3 <= 10000) ”
  &&  “ (PackageMinimum n q2 p2 retval_2 ) ”
  &&  “ (PackageMinimum n q1 p1 retval ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q1) ”
  &&  “ (q1 <= 10000) ”
  &&  “ (1 <= p1) ”
  &&  “ (p1 <= 10000) ”
  &&  “ (1 <= q2) ”
  &&  “ (q2 <= 10000) ”
  &&  “ (1 <= p2) ”
  &&  “ (p2 <= 10000) ”
  &&  “ (1 <= q3) ”
  &&  “ (q3 <= 10000) ”
  &&  “ (1 <= p3) ”
  &&  “ (p3 <= 10000) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_package_cost_safety_wit_1 : package_cost_safety_wit_1.
Axiom proof_of_package_cost_safety_wit_2 : package_cost_safety_wit_2.
Axiom proof_of_package_cost_safety_wit_3 : package_cost_safety_wit_3.
Axiom proof_of_package_cost_safety_wit_4 : package_cost_safety_wit_4.
Axiom proof_of_package_cost_safety_wit_5 : package_cost_safety_wit_5.
Axiom proof_of_package_cost_return_wit_1 : package_cost_return_wit_1.
Axiom proof_of_buy_pencils_return_wit_1 : buy_pencils_return_wit_1.
Axiom proof_of_buy_pencils_return_wit_2 : buy_pencils_return_wit_2.
Axiom proof_of_buy_pencils_return_wit_3 : buy_pencils_return_wit_3.
Axiom proof_of_buy_pencils_return_wit_4 : buy_pencils_return_wit_4.
Axiom proof_of_buy_pencils_partial_solve_wit_1 : buy_pencils_partial_solve_wit_1.
Axiom proof_of_buy_pencils_partial_solve_wit_2 : buy_pencils_partial_solve_wit_2.
Axiom proof_of_buy_pencils_partial_solve_wit_3 : buy_pencils_partial_solve_wit_3.

End VC_Correct.
