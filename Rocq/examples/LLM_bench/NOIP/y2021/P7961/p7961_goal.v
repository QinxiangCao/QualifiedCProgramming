From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Import p7961_c_program.
From SimpleC.Verification Require Import array3_strategy_goal.
From SimpleC.Verification Require Import array3_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Import p7961_c_program_spec.
Import p7961_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7961.p7961_lib.
Local Open Scope sac_scope.

(*----- Function modular_product -----*)

Definition modular_product_safety_wit_1 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ (((first * second ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition modular_product_safety_wit_2 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ ((first * second ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (first * second )) ”
.

Definition modular_product_safety_wit_3 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition modular_product_return_wit_1 :=
(
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  TT && emp 
|--
  “ ((signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)) = ((first * second ) % ( 998244353 ) )) ”
  &&  “ (0 <= (signed_last_nbits (((first * second ) % ( 998244353 ) )) (32))) ”
  &&  “ ((signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  emp
) \/
(
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  TT && emp 
|--
  “ ((signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ (0 <= (signed_last_nbits (((first * second ) % ( 998244353 ) )) (32))) ”
  &&  “ ((signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)) = ((first * second ) % ( 998244353 ) )) ”
  &&  emp
).

Definition modular_product_return_wit_1_split_goal_1 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)) < 998244353)
.

Definition modular_product_return_wit_1_split_goal_2 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  (0 <= (signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)))
.

Definition modular_product_return_wit_1_split_goal_3 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((signed_last_nbits (((first * second ) % ( 998244353 ) )) (32)) = ((first * second ) % ( 998244353 ) ))
.

(*----- Function modular_sum -----*)

Definition modular_sum_safety_wit_1 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ ((first + second ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first + second )) ”
.

Definition modular_sum_safety_wit_2 :=
forall (first: Z) (second: Z)  (PreH1 : (0 <= first)) (PreH2 : (first < 998244353)) (PreH3 : (0 <= second)) (PreH4 : (second < 998244353)),
  ((( &( "sum" ) )) # Int  |-> (first + second ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition modular_sum_safety_wit_3 :=
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) >= 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  ((( &( "sum" ) )) # Int  |-> (first + second ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ (((first + second ) - 998244353 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((first + second ) - 998244353 )) ”
.

Definition modular_sum_safety_wit_4 :=
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) >= 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  ((( &( "sum" ) )) # Int  |-> (first + second ))
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition modular_sum_return_wit_1 :=
(
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) >= 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  TT && emp 
|--
  “ (((first + second ) - 998244353 ) = ((first + second ) % ( 998244353 ) )) ”
  &&  “ (0 <= ((first + second ) - 998244353 )) ”
  &&  “ (((first + second ) - 998244353 ) < 998244353) ”
  &&  emp
) \/
(
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) >= 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  TT && emp 
|--
  “ (((first + second ) - 998244353 ) = ((first + second ) % ( 998244353 ) )) ”
  &&  emp
).

Definition modular_sum_return_wit_1_split_goal_1 :=
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) >= 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  (((first + second ) - 998244353 ) = ((first + second ) % ( 998244353 ) ))
.

Definition modular_sum_return_wit_2 :=
(
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) < 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  TT && emp 
|--
  “ ((first + second ) = ((first + second ) % ( 998244353 ) )) ”
  &&  “ (0 <= (first + second )) ”
  &&  “ ((first + second ) < 998244353) ”
  &&  emp
) \/
(
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) < 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  TT && emp 
|--
  “ ((first + second ) = ((first + second ) % ( 998244353 ) )) ”
  &&  emp
).

Definition modular_sum_return_wit_2_split_goal_1 :=
forall (first: Z) (second: Z)  (PreH1 : ((first + second ) < 998244353)) (PreH2 : (0 <= first)) (PreH3 : (first < 998244353)) (PreH4 : (0 <= second)) (PreH5 : (second < 998244353)),
  ((first + second ) = ((first + second ) % ( 998244353 ) ))
.

(*----- Function build_binomial_table -----*)

Definition build_binomial_table_safety_wit_1 :=
forall (coefficients: (@list (@list Z))) (count: Z) (choose: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_table_safety_wit_2 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z)  (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_table_safety_wit_3 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z)  (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_4 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  ((( &( "picked" ) )) # Int  |->_)
  **  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (0) (1) ((Znth total coefficients inhabitant)))) (coefficients)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_5 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ ((total - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total - 1 )) ”
.

Definition build_binomial_table_safety_wit_6 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ ((picked - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (picked - 1 )) ”
.

Definition build_binomial_table_safety_wit_7 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ ((total - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total - 1 )) ”
.

Definition build_binomial_table_safety_wit_8 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_9 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_10 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_11 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked < total)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= total)) (PreH8 : (total <= count)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (total + 1 ))) (PreH11 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (picked) (retval) ((Znth total coefficients inhabitant)))) (coefficients)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ ((picked + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (picked + 1 )) ”
.

Definition build_binomial_table_safety_wit_12 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked < total)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= total)) (PreH8 : (total <= count)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (total + 1 ))) (PreH11 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (picked) (retval) ((Znth total coefficients inhabitant)))) (coefficients)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_13 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_safety_wit_14 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (total) (1) ((Znth total coefficients inhabitant)))) (coefficients)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + 1 )) ”
.

Definition build_binomial_table_safety_wit_15 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (total) (1) ((Znth total coefficients inhabitant)))) (coefficients)) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_table_entail_wit_1 :=
(
forall (coefficients: (@list (@list Z))) (count: Z) (choose: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)),
  (IntArray2.full choose 31 31 coefficients )
|--
  EX (coefficients_2: (@list (@list Z))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients_2 0 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)),
  TT && emp 
|--
  “ (BinomialTablePrefix coefficients 0 0 ) ”
  &&  emp
).

Definition build_binomial_table_entail_wit_1_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)),
  (BinomialTablePrefix coefficients 0 0 )
.

Definition build_binomial_table_entail_wit_2 :=
(
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (0) (1) ((Znth total coefficients inhabitant)))) (coefficients)) )
|--
  EX (coefficients_2: (@list (@list Z))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients_2 total 1 ) ”
  &&  (IntArray2.full choose 31 31 coefficients_2 )
) \/
(
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  TT && emp 
|--
  “ (BinomialTablePrefix ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (0) (1) ((Znth total coefficients inhabitant)))) (coefficients)) total 1 ) ”
  &&  emp
).

Definition build_binomial_table_entail_wit_2_split_goal_1 :=
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  (BinomialTablePrefix ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (0) (1) ((Znth total coefficients inhabitant)))) (coefficients)) total 1 )
.

Definition build_binomial_table_entail_wit_3 :=
(
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked < total)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= total)) (PreH8 : (total <= count)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (total + 1 ))) (PreH11 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (picked) (retval) ((Znth total coefficients inhabitant)))) (coefficients)) )
|--
  EX (coefficients_2: (@list (@list Z))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= (picked + 1 )) ”
  &&  “ ((picked + 1 ) <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients_2 total (picked + 1 ) ) ”
  &&  (IntArray2.full choose 31 31 coefficients_2 )
) \/
(
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked < total)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= total)) (PreH8 : (total <= count)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (total + 1 ))) (PreH11 : (BinomialTablePrefix coefficients total picked )),
  TT && emp 
|--
  “ (BinomialTablePrefix ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (picked) (retval) ((Znth total coefficients inhabitant)))) (coefficients)) total (picked + 1 ) ) ”
  &&  emp
).

Definition build_binomial_table_entail_wit_3_split_goal_1 :=
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked < total)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= total)) (PreH8 : (total <= count)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (total + 1 ))) (PreH11 : (BinomialTablePrefix coefficients total picked )),
  (BinomialTablePrefix ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (picked) (retval) ((Znth total coefficients inhabitant)))) (coefficients)) total (picked + 1 ) )
.

Definition build_binomial_table_entail_wit_4 :=
(
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (total) (1) ((Znth total coefficients inhabitant)))) (coefficients)) )
|--
  EX (coefficients_2: (@list (@list Z))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= (total + 1 )) ”
  &&  “ ((total + 1 ) <= (count + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients_2 (total + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients_2 )
) \/
(
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  TT && emp 
|--
  “ (BinomialTablePrefix ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (total) (1) ((Znth total coefficients inhabitant)))) (coefficients)) (total + 1 ) 0 ) ”
  &&  emp
).

Definition build_binomial_table_entail_wit_4_split_goal_1 :=
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (BinomialTablePrefix ((@replace_Znth (@list Z)) (total) (((@replace_Znth Z) (total) (1) ((Znth total coefficients inhabitant)))) (coefficients)) (total + 1 ) 0 )
.

Definition build_binomial_table_return_wit_1 :=
(
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z)  (PreH1 : (total > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  (IntArray2.full choose 31 31 coefficients )
|--
  EX (coefficients_2: (@list (@list Z))) ,
  “ (BinomialTablePrefix coefficients_2 (count + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients_2 )
) \/
(
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z)  (PreH1 : (total > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  TT && emp 
|--
  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  emp
).

Definition build_binomial_table_return_wit_1_split_goal_1 :=
forall (count: Z) (coefficients: (@list (@list Z))) (total: Z)  (PreH1 : (total > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  (BinomialTablePrefix coefficients (count + 1 ) 0 )
.

Definition build_binomial_table_partial_solve_wit_1 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (total <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= (count + 1 ))) (PreH6 : (BinomialTablePrefix coefficients total 0 )),
  (IntArray2.full choose 31 31 coefficients )
|--
  “ (total <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (count + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients total 0 ) ”
  &&  ((((choose + (total * (31 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (total * (31 * sizeof(INT)))) 0 0 31 (Znth total coefficients inhabitant) )
  **  (IntArray2.missing_i choose total 0 31 31 coefficients )
.

Definition build_binomial_table_partial_solve_wit_2 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
|--
  “ (picked < total) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients total picked ) ”
  &&  ((((choose + ((total - 1 ) * (31 * sizeof(INT)))) + ((picked - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)))
  **  (IntArray.missing_i (choose + ((total - 1 ) * (31 * sizeof(INT)))) (picked - 1 ) 0 31 (Znth (total - 1 ) coefficients inhabitant) )
  **  (IntArray2.missing_i choose (total - 1 ) 0 31 31 coefficients )
.

Definition build_binomial_table_partial_solve_wit_3 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
|--
  “ (picked < total) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients total picked ) ”
  &&  ((((choose + ((total - 1 ) * (31 * sizeof(INT)))) + (picked * sizeof(INT)))) # Int  |-> ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)))
  **  (IntArray.missing_i (choose + ((total - 1 ) * (31 * sizeof(INT)))) picked 0 31 (Znth (total - 1 ) coefficients inhabitant) )
  **  (IntArray2.missing_i choose (total - 1 ) 0 31 31 coefficients )
.

Definition build_binomial_table_partial_solve_wit_4_pure :=
(
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
) \/
(
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : (picked >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (count >= INT_MIN)) (PreH7 : (picked < total)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= total)) (PreH11 : (total <= count)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (total + 1 ))) (PreH14 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
).

Definition build_binomial_table_partial_solve_wit_4_pure_split_goal_1 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : (picked >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (count >= INT_MIN)) (PreH7 : (picked < total)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= total)) (PreH11 : (total <= count)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (total + 1 ))) (PreH14 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
.

Definition build_binomial_table_partial_solve_wit_4_pure_split_goal_2 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : (picked >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (count >= INT_MIN)) (PreH7 : (picked < total)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= total)) (PreH11 : (total <= count)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (total + 1 ))) (PreH14 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
.

Definition build_binomial_table_partial_solve_wit_4_pure_split_goal_3 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : (picked >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (count >= INT_MIN)) (PreH7 : (picked < total)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= total)) (PreH11 : (total <= count)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (total + 1 ))) (PreH14 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (0 <= ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
.

Definition build_binomial_table_partial_solve_wit_4_pure_split_goal_4 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : (picked >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (count >= INT_MIN)) (PreH7 : (picked < total)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= total)) (PreH11 : (total <= count)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (total + 1 ))) (PreH14 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "picked" ) )) # Int  |-> picked)
|--
  “ (((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
.

Definition build_binomial_table_partial_solve_wit_4_aux :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked < total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (picked < total) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients total picked ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
.

Definition build_binomial_table_partial_solve_wit_4 := build_binomial_table_partial_solve_wit_4_pure -> build_binomial_table_partial_solve_wit_4_aux.

Definition build_binomial_table_partial_solve_wit_5 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked < total)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= total)) (PreH8 : (total <= count)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (total + 1 ))) (PreH11 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
|--
  “ (retval = ((((@Znth Z) ((picked - 1 )) ((Znth (total - 1 ) coefficients inhabitant)) (0)) + ((@Znth Z) (picked) ((Znth (total - 1 ) coefficients inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (picked < total) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients total picked ) ”
  &&  ((((choose + (total * (31 * sizeof(INT)))) + (picked * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (total * (31 * sizeof(INT)))) picked 0 31 (Znth total coefficients inhabitant) )
  **  (IntArray2.missing_i choose total 0 31 31 coefficients )
.

Definition build_binomial_table_partial_solve_wit_6 :=
forall (count: Z) (choose: Z) (coefficients: (@list (@list Z))) (total: Z) (picked: Z)  `(Inhabited (@list Z)) (PreH1 : (picked >= total)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= total)) (PreH5 : (total <= count)) (PreH6 : (1 <= picked)) (PreH7 : (picked <= (total + 1 ))) (PreH8 : (BinomialTablePrefix coefficients total picked )),
  (IntArray2.full choose 31 31 coefficients )
|--
  “ (picked >= total) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= count) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (total + 1 )) ”
  &&  “ (BinomialTablePrefix coefficients total picked ) ”
  &&  ((((choose + (total * (31 * sizeof(INT)))) + (total * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (total * (31 * sizeof(INT)))) total 0 31 (Znth total coefficients inhabitant) )
  **  (IntArray2.missing_i choose total 0 31 31 coefficients )
.

(*----- Function build_weight_powers -----*)

Definition build_weight_powers_safety_wit_1 :=
forall (values: (@list Z)) (power_values: (@list (@list Z))) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  ((( &( "exponent" ) )) # Int  |->_)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_weight_powers_safety_wit_2 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  ((( &( "weight" ) )) # Int  |-> (Znth exponent values 0))
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_weight_powers_safety_wit_3 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  ((( &( "weight" ) )) # Int  |-> (Znth exponent values 0))
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_weight_powers_safety_wit_4 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  `(Inhabited (@list Z)) (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  ((( &( "picked" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (0) (1) ((Znth exponent power_values inhabitant)))) (power_values)) )
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  ((( &( "weight" ) )) # Int  |-> (Znth exponent values 0))
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_weight_powers_safety_wit_5 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked <= count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ ((picked - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (picked - 1 )) ”
.

Definition build_weight_powers_safety_wit_6 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked <= count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_weight_powers_safety_wit_7 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked <= count)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH10 : (0 <= exponent)) (PreH11 : (exponent <= last_exponent)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (count + 1 ))) (PreH14 : (weight = (Znth exponent values 0))) (PreH15 : (1 <= weight)) (PreH16 : (weight < 998244353)) (PreH17 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (picked) (retval) ((Znth exponent power_values inhabitant)))) (power_values)) )
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ ((picked + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (picked + 1 )) ”
.

Definition build_weight_powers_safety_wit_8 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked <= count)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH10 : (0 <= exponent)) (PreH11 : (exponent <= last_exponent)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (count + 1 ))) (PreH14 : (weight = (Znth exponent values 0))) (PreH15 : (1 <= weight)) (PreH16 : (weight < 998244353)) (PreH17 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (picked) (retval) ((Znth exponent power_values inhabitant)))) (power_values)) )
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_weight_powers_safety_wit_9 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked > count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ ((exponent + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (exponent + 1 )) ”
.

Definition build_weight_powers_safety_wit_10 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked > count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_weight_powers_entail_wit_1 :=
(
forall (values: (@list Z)) (power_values: (@list (@list Z))) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (power_values_2: (@list (@list Z))) ,
  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (last_exponent + 1 )) ”
  &&  “ (WeightPowerTablePrefix power_values_2 values count 0 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values_2 )
) \/
(
forall (values: (@list Z)) (power_values: (@list (@list Z))) (last_exponent: Z) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  TT && emp 
|--
  “ (WeightPowerTablePrefix power_values values count 0 0 ) ”
  &&  emp
).

Definition build_weight_powers_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (power_values: (@list (@list Z))) (last_exponent: Z) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (WeightPowerTablePrefix power_values values count 0 0 )
.

Definition build_weight_powers_entail_wit_2 :=
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  `(Inhabited (@list Z)) (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (IntArray2.full powers 101 31 ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (0) (1) ((Znth exponent power_values inhabitant)))) (power_values)) )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  EX (power_values_2: (@list (@list Z))) ,
  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((Znth exponent values 0) = (Znth exponent values 0)) ”
  &&  “ (1 <= (Znth exponent values 0)) ”
  &&  “ ((Znth exponent values 0) < 998244353) ”
  &&  “ (WeightPowerTablePrefix power_values_2 values count exponent 1 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values_2 )
) \/
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z)  `(Inhabited (@list Z)) (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  TT && emp 
|--
  “ (WeightPowerTablePrefix ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (0) (1) ((Znth exponent power_values inhabitant)))) (power_values)) values count exponent 1 ) ”
  &&  emp
).

Definition build_weight_powers_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z)  `(Inhabited (@list Z)) (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (WeightPowerTablePrefix ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (0) (1) ((Znth exponent power_values inhabitant)))) (power_values)) values count exponent 1 )
.

Definition build_weight_powers_entail_wit_3 :=
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked <= count)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH10 : (0 <= exponent)) (PreH11 : (exponent <= last_exponent)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (count + 1 ))) (PreH14 : (weight = (Znth exponent values 0))) (PreH15 : (1 <= weight)) (PreH16 : (weight < 998244353)) (PreH17 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (picked) (retval) ((Znth exponent power_values inhabitant)))) (power_values)) )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  EX (power_values_2: (@list (@list Z))) ,
  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (1 <= (picked + 1 )) ”
  &&  “ ((picked + 1 ) <= (count + 1 )) ”
  &&  “ (weight = (Znth exponent values 0)) ”
  &&  “ (1 <= weight) ”
  &&  “ (weight < 998244353) ”
  &&  “ (WeightPowerTablePrefix power_values_2 values count exponent (picked + 1 ) ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values_2 )
) \/
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked <= count)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH10 : (0 <= exponent)) (PreH11 : (exponent <= last_exponent)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (count + 1 ))) (PreH14 : (weight = (Znth exponent values 0))) (PreH15 : (1 <= weight)) (PreH16 : (weight < 998244353)) (PreH17 : (WeightPowerTablePrefix power_values values count exponent picked )),
  TT && emp 
|--
  “ (WeightPowerTablePrefix ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (picked) (retval) ((Znth exponent power_values inhabitant)))) (power_values)) values count exponent (picked + 1 ) ) ”
  &&  emp
).

Definition build_weight_powers_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked <= count)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH10 : (0 <= exponent)) (PreH11 : (exponent <= last_exponent)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (count + 1 ))) (PreH14 : (weight = (Znth exponent values 0))) (PreH15 : (1 <= weight)) (PreH16 : (weight < 998244353)) (PreH17 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (WeightPowerTablePrefix ((@replace_Znth (@list Z)) (exponent) (((@replace_Znth Z) (picked) (retval) ((Znth exponent power_values inhabitant)))) (power_values)) values count exponent (picked + 1 ) )
.

Definition build_weight_powers_entail_wit_4 :=
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked > count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (power_values_2: (@list (@list Z))) ,
  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= (exponent + 1 )) ”
  &&  “ ((exponent + 1 ) <= (last_exponent + 1 )) ”
  &&  “ (WeightPowerTablePrefix power_values_2 values count (exponent + 1 ) 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values_2 )
) \/
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked > count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  TT && emp 
|--
  “ (WeightPowerTablePrefix power_values values count (exponent + 1 ) 0 ) ”
  &&  emp
).

Definition build_weight_powers_entail_wit_4_split_goal_1 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  (PreH1 : (picked > count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (WeightPowerTablePrefix power_values values count (exponent + 1 ) 0 )
.

Definition build_weight_powers_return_wit_1 :=
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  (PreH1 : (exponent > last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (power_values_2: (@list (@list Z))) ,
  “ (WeightPowerTablePrefix power_values_2 values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values_2 )
) \/
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z)  (PreH1 : (exponent > last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  TT && emp 
|--
  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  emp
).

Definition build_weight_powers_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (power_values: (@list (@list Z))) (exponent: Z)  (PreH1 : (exponent > last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )
.

Definition build_weight_powers_partial_solve_wit_1 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (exponent <= last_exponent) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= (last_exponent + 1 )) ”
  &&  “ (WeightPowerTablePrefix power_values values count exponent 0 ) ”
  &&  (((weights + (exponent * sizeof(INT)))) # Int  |-> (Znth exponent values 0))
  **  (IntArray.missing_i weights exponent 0 (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
.

Definition build_weight_powers_partial_solve_wit_2 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z)  `(Inhabited (@list Z)) (PreH1 : (exponent <= last_exponent)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= (last_exponent + 1 ))) (PreH9 : (WeightPowerTablePrefix power_values values count exponent 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (exponent <= last_exponent) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= (last_exponent + 1 )) ”
  &&  “ (WeightPowerTablePrefix power_values values count exponent 0 ) ”
  &&  ((((powers + (exponent * (31 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (powers + (exponent * (31 * sizeof(INT)))) 0 0 31 (Znth exponent power_values inhabitant) )
  **  (IntArray2.missing_i powers exponent 0 101 31 power_values )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition build_weight_powers_partial_solve_wit_3 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (picked <= count) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (count + 1 )) ”
  &&  “ (weight = (Znth exponent values 0)) ”
  &&  “ (1 <= weight) ”
  &&  “ (weight < 998244353) ”
  &&  “ (WeightPowerTablePrefix power_values values count exponent picked ) ”
  &&  ((((powers + (exponent * (31 * sizeof(INT)))) + ((picked - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)))
  **  (IntArray.missing_i (powers + (exponent * (31 * sizeof(INT)))) (picked - 1 ) 0 31 (Znth exponent power_values inhabitant) )
  **  (IntArray2.missing_i powers exponent 0 101 31 power_values )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition build_weight_powers_partial_solve_wit_4_pure :=
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 power_values )
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0))) ”
) \/
(
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  `(Inhabited (@list Z)) (PreH1 : (weight <= INT_MAX)) (PreH2 : (picked <= INT_MAX)) (PreH3 : (exponent <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : (last_exponent <= INT_MAX)) (PreH6 : (weight >= INT_MIN)) (PreH7 : (picked >= INT_MIN)) (PreH8 : (exponent >= INT_MIN)) (PreH9 : (count >= INT_MIN)) (PreH10 : (last_exponent >= INT_MIN)) (PreH11 : (picked <= count)) (PreH12 : (0 <= last_exponent)) (PreH13 : (last_exponent <= 100)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH17 : (0 <= exponent)) (PreH18 : (exponent <= last_exponent)) (PreH19 : (1 <= picked)) (PreH20 : (picked <= (count + 1 ))) (PreH21 : (weight = (Znth exponent values 0))) (PreH22 : (1 <= weight)) (PreH23 : (weight < 998244353)) (PreH24 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 power_values )
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0))) ”
  &&  “ (((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
).

Definition build_weight_powers_partial_solve_wit_4_pure_split_goal_1 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  `(Inhabited (@list Z)) (PreH1 : (weight <= INT_MAX)) (PreH2 : (picked <= INT_MAX)) (PreH3 : (exponent <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : (last_exponent <= INT_MAX)) (PreH6 : (weight >= INT_MIN)) (PreH7 : (picked >= INT_MIN)) (PreH8 : (exponent >= INT_MIN)) (PreH9 : (count >= INT_MIN)) (PreH10 : (last_exponent >= INT_MIN)) (PreH11 : (picked <= count)) (PreH12 : (0 <= last_exponent)) (PreH13 : (last_exponent <= 100)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH17 : (0 <= exponent)) (PreH18 : (exponent <= last_exponent)) (PreH19 : (1 <= picked)) (PreH20 : (picked <= (count + 1 ))) (PreH21 : (weight = (Znth exponent values 0))) (PreH22 : (1 <= weight)) (PreH23 : (weight < 998244353)) (PreH24 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 power_values )
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0))) ”
.

Definition build_weight_powers_partial_solve_wit_4_pure_split_goal_2 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  `(Inhabited (@list Z)) (PreH1 : (weight <= INT_MAX)) (PreH2 : (picked <= INT_MAX)) (PreH3 : (exponent <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : (last_exponent <= INT_MAX)) (PreH6 : (weight >= INT_MIN)) (PreH7 : (picked >= INT_MIN)) (PreH8 : (exponent >= INT_MIN)) (PreH9 : (count >= INT_MIN)) (PreH10 : (last_exponent >= INT_MIN)) (PreH11 : (picked <= count)) (PreH12 : (0 <= last_exponent)) (PreH13 : (last_exponent <= 100)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH17 : (0 <= exponent)) (PreH18 : (exponent <= last_exponent)) (PreH19 : (1 <= picked)) (PreH20 : (picked <= (count + 1 ))) (PreH21 : (weight = (Znth exponent values 0))) (PreH22 : (1 <= weight)) (PreH23 : (weight < 998244353)) (PreH24 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 power_values )
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "weight" ) )) # Int  |-> weight)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
.

Definition build_weight_powers_partial_solve_wit_4_aux :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z)  `(Inhabited (@list Z)) (PreH1 : (picked <= count)) (PreH2 : (0 <= last_exponent)) (PreH3 : (last_exponent <= 100)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH7 : (0 <= exponent)) (PreH8 : (exponent <= last_exponent)) (PreH9 : (1 <= picked)) (PreH10 : (picked <= (count + 1 ))) (PreH11 : (weight = (Znth exponent values 0))) (PreH12 : (1 <= weight)) (PreH13 : (weight < 998244353)) (PreH14 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= ((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0))) ”
  &&  “ (((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= weight) ”
  &&  “ (weight < 998244353) ”
  &&  “ (picked <= count) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (count + 1 )) ”
  &&  “ (weight = (Znth exponent values 0)) ”
  &&  “ (1 <= weight) ”
  &&  “ (weight < 998244353) ”
  &&  “ (WeightPowerTablePrefix power_values values count exponent picked ) ”
  &&  (IntArray2.full powers 101 31 power_values )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition build_weight_powers_partial_solve_wit_4 := build_weight_powers_partial_solve_wit_4_pure -> build_weight_powers_partial_solve_wit_4_aux.

Definition build_weight_powers_partial_solve_wit_5 :=
forall (values: (@list Z)) (last_exponent: Z) (count: Z) (weights: Z) (powers: Z) (power_values: (@list (@list Z))) (exponent: Z) (picked: Z) (weight: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (picked <= count)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))) (PreH10 : (0 <= exponent)) (PreH11 : (exponent <= last_exponent)) (PreH12 : (1 <= picked)) (PreH13 : (picked <= (count + 1 ))) (PreH14 : (weight = (Znth exponent values 0))) (PreH15 : (1 <= weight)) (PreH16 : (weight < 998244353)) (PreH17 : (WeightPowerTablePrefix power_values values count exponent picked )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (retval = ((((@Znth Z) ((picked - 1 )) ((Znth exponent power_values inhabitant)) (0)) * weight ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (picked <= count) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (1 <= picked) ”
  &&  “ (picked <= (count + 1 )) ”
  &&  “ (weight = (Znth exponent values 0)) ”
  &&  “ (1 <= weight) ”
  &&  “ (weight < 998244353) ”
  &&  “ (WeightPowerTablePrefix power_values values count exponent picked ) ”
  &&  ((((powers + (exponent * (31 * sizeof(INT)))) + (picked * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (powers + (exponent * (31 * sizeof(INT)))) picked 0 31 (Znth exponent power_values inhabitant) )
  **  (IntArray2.missing_i powers exponent 0 101 31 power_values )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

(*----- Function evaluate_carry_bits -----*)

Definition evaluate_carry_bits_safety_wit_1 :=
forall (carry: Z) (point: Z)  (PreH1 : (0 <= carry)) (PreH2 : (carry <= 15)) (PreH3 : (0 <= point)) (PreH4 : (point < 998244353)),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "point" ) )) # Int  |-> point)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_carry_bits_safety_wit_2 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (0 <= carry_2)) (PreH2 : (carry_2 <= carry)) (PreH3 : (carry <= 15)) (PreH4 : (0 <= point)) (PreH5 : (point < 998244353)) (PreH6 : (0 <= value)) (PreH7 : (value < 998244353)) (PreH8 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_carry_bits_safety_wit_3 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (carry_2 > 0)) (PreH2 : (0 <= carry_2)) (PreH3 : (carry_2 <= carry)) (PreH4 : (carry <= 15)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (0 <= value)) (PreH8 : (value < 998244353)) (PreH9 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((carry_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_carry_bits_safety_wit_4 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (carry_2 > 0)) (PreH2 : (0 <= carry_2)) (PreH3 : (carry_2 <= carry)) (PreH4 : (carry <= 15)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (0 <= value)) (PreH8 : (value < 998244353)) (PreH9 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_carry_bits_safety_wit_5 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (carry_2 > 0)) (PreH2 : (0 <= carry_2)) (PreH3 : (carry_2 <= carry)) (PreH4 : (carry <= 15)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (0 <= value)) (PreH8 : (value < 998244353)) (PreH9 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_carry_bits_safety_wit_6 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> retval)
|--
  “ ((carry_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_carry_bits_safety_wit_7 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> retval)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_carry_bits_safety_wit_8 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((carry_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_carry_bits_safety_wit_9 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "carry" ) )) # Int  |-> carry_2)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_carry_bits_entail_wit_1 :=
(
forall (carry: Z) (point: Z)  (PreH1 : (0 <= carry)) (PreH2 : (carry <= 15)) (PreH3 : (0 <= point)) (PreH4 : (point < 998244353)),
  TT && emp 
|--
  “ (0 <= carry) ”
  &&  “ (carry <= carry) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 998244353) ”
  &&  “ (CarryEvaluationProgress carry carry point 1 ) ”
  &&  emp
) \/
(
forall (carry: Z) (point: Z)  (PreH1 : (0 <= carry)) (PreH2 : (carry <= 15)) (PreH3 : (0 <= point)) (PreH4 : (point < 998244353)),
  TT && emp 
|--
  “ (CarryEvaluationProgress carry carry point 1 ) ”
  &&  emp
).

Definition evaluate_carry_bits_entail_wit_1_split_goal_1 :=
forall (carry: Z) (point: Z)  (PreH1 : (0 <= carry)) (PreH2 : (carry <= 15)) (PreH3 : (0 <= point)) (PreH4 : (point < 998244353)),
  (CarryEvaluationProgress carry carry point 1 )
.

Definition evaluate_carry_bits_entail_wit_2_1 :=
(
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (0 <= (carry_2 ÷ 2 )) ”
  &&  “ ((carry_2 ÷ 2 ) <= carry) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (CarryEvaluationProgress carry (carry_2 ÷ 2 ) point retval ) ”
  &&  emp
) \/
(
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (CarryEvaluationProgress carry (carry_2 ÷ 2 ) point ((value * point ) % ( 998244353 ) ) ) ”
  &&  “ ((carry_2 ÷ 2 ) <= carry) ”
  &&  “ (0 <= (carry_2 ÷ 2 )) ”
  &&  emp
).

Definition evaluate_carry_bits_entail_wit_2_1_split_goal_1 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  (CarryEvaluationProgress carry (carry_2 ÷ 2 ) point ((value * point ) % ( 998244353 ) ) )
.

Definition evaluate_carry_bits_entail_wit_2_1_split_goal_2 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  ((carry_2 ÷ 2 ) <= carry)
.

Definition evaluate_carry_bits_entail_wit_2_1_split_goal_3 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z) (retval: Z)  (PreH1 : (retval = ((value * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : ((carry_2 % ( 2 ) ) <> 0)) (PreH5 : (carry_2 > 0)) (PreH6 : (0 <= carry_2)) (PreH7 : (carry_2 <= carry)) (PreH8 : (carry <= 15)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= value)) (PreH12 : (value < 998244353)) (PreH13 : (CarryEvaluationProgress carry carry_2 point value )),
  (0 <= (carry_2 ÷ 2 ))
.

Definition evaluate_carry_bits_entail_wit_2_2 :=
(
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (0 <= (carry_2 ÷ 2 )) ”
  &&  “ ((carry_2 ÷ 2 ) <= carry) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (CarryEvaluationProgress carry (carry_2 ÷ 2 ) point value ) ”
  &&  emp
) \/
(
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (CarryEvaluationProgress carry (carry_2 ÷ 2 ) point value ) ”
  &&  “ ((carry_2 ÷ 2 ) <= carry) ”
  &&  “ (0 <= (carry_2 ÷ 2 )) ”
  &&  emp
).

Definition evaluate_carry_bits_entail_wit_2_2_split_goal_1 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  (CarryEvaluationProgress carry (carry_2 ÷ 2 ) point value )
.

Definition evaluate_carry_bits_entail_wit_2_2_split_goal_2 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  ((carry_2 ÷ 2 ) <= carry)
.

Definition evaluate_carry_bits_entail_wit_2_2_split_goal_3 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) = 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  (0 <= (carry_2 ÷ 2 ))
.

Definition evaluate_carry_bits_return_wit_1 :=
(
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (carry_2 <= 0)) (PreH2 : (0 <= carry_2)) (PreH3 : (carry_2 <= carry)) (PreH4 : (carry <= 15)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (0 <= value)) (PreH8 : (value < 998244353)) (PreH9 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (value = (CarryBitsEvaluation (carry) (point))) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  emp
) \/
(
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (carry_2 <= 0)) (PreH2 : (0 <= carry_2)) (PreH3 : (carry_2 <= carry)) (PreH4 : (carry <= 15)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (0 <= value)) (PreH8 : (value < 998244353)) (PreH9 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (value = (CarryBitsEvaluation (carry) (point))) ”
  &&  emp
).

Definition evaluate_carry_bits_return_wit_1_split_goal_1 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : (carry_2 <= 0)) (PreH2 : (0 <= carry_2)) (PreH3 : (carry_2 <= carry)) (PreH4 : (carry <= 15)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (0 <= value)) (PreH8 : (value < 998244353)) (PreH9 : (CarryEvaluationProgress carry carry_2 point value )),
  (value = (CarryBitsEvaluation (carry) (point)))
.

Definition evaluate_carry_bits_partial_solve_wit_1 :=
forall (carry: Z) (point: Z) (carry_2: Z) (value: Z)  (PreH1 : ((carry_2 % ( 2 ) ) <> 0)) (PreH2 : (carry_2 > 0)) (PreH3 : (0 <= carry_2)) (PreH4 : (carry_2 <= carry)) (PreH5 : (carry <= 15)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (0 <= value)) (PreH9 : (value < 998244353)) (PreH10 : (CarryEvaluationProgress carry carry_2 point value )),
  TT && emp 
|--
  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ ((carry_2 % ( 2 ) ) <> 0) ”
  &&  “ (carry_2 > 0) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= carry) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (CarryEvaluationProgress carry carry_2 point value ) ”
  &&  emp
.

(*----- Function evaluate_sequence_polynomial -----*)

Definition evaluate_sequence_polynomial_safety_wit_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH8 : (WeightPowerTableConsistent power_values last_exponent count )),
  ((( &( "terminal" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((last_exponent + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_exponent + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH8 : (WeightPowerTableConsistent power_values last_exponent count )),
  ((( &( "terminal" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_3 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH8 : (WeightPowerTableConsistent power_values last_exponent count )),
  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "terminal" ) )) # Int  |-> (last_exponent + 1 ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_4 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_5 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= used)) (PreH13 : (used <= count)) (PreH14 : (0 <= carry)) (PreH15 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH16 : (carry <= 16)) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((used <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_6 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= used)) (PreH13 : (used <= count)) (PreH14 : (0 <= carry)) (PreH15 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH16 : (carry <= 16)) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_sequence_polynomial_safety_wit_7 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= count)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH17 : (carry <= 16)) (PreH18 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_8 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z) (retval: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval = (CarryBitsEvaluation (carry) (point)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (used = count)) (PreH5 : (carry <= (used ÷ 2 ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 30)) (PreH8 : (0 <= last_exponent)) (PreH9 : (last_exponent <= 100)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (terminal = (last_exponent + 1 ))) (PreH13 : (1 <= terminal)) (PreH14 : (terminal <= 101)) (PreH15 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH16 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH21 : (carry <= 16)) (PreH22 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (retval) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ ((carry + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (carry + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_9 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z) (retval: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval = (CarryBitsEvaluation (carry) (point)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (used = count)) (PreH5 : (carry <= (used ÷ 2 ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 30)) (PreH8 : (0 <= last_exponent)) (PreH9 : (last_exponent <= 100)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (terminal = (last_exponent + 1 ))) (PreH13 : (1 <= terminal)) (PreH14 : (terminal <= 101)) (PreH15 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH16 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH21 : (carry <= 16)) (PreH22 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (retval) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_10 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (used <> count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (0) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ ((carry + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (carry + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_11 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (used <> count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (0) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_12 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= count)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH17 : (carry <= 16)) (PreH18 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_13 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= count)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH17 : (carry <= 16)) (PreH18 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_14 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : ((-1) <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_15 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  (PreH1 : (exponent >= 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_16 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_17 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((used <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_18 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_sequence_polynomial_safety_wit_19 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_20 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "picked" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_21 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= (used ÷ 2 ))) (PreH18 : (carry <= 15)) (PreH19 : (0 <= picked)) (PreH20 : (picked <= ((count - used ) + 1 ))) (PreH21 : (0 <= value)) (PreH22 : (value < 998244353)) (PreH23 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH24 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((count - used ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count - used )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_22 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "bits" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((carry + picked ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (carry + picked )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_23 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "next_carry" ) )) # Int  |->_)
  **  ((( &( "bits" ) )) # Int  |-> (carry + picked ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (((carry + picked ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_24 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "next_carry" ) )) # Int  |->_)
  **  ((( &( "bits" ) )) # Int  |-> (carry + picked ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_sequence_polynomial_safety_wit_25 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= (used ÷ 2 ))) (PreH18 : (carry <= 15)) (PreH19 : (0 <= picked)) (PreH20 : (picked <= (count - used ))) (PreH21 : (bits = (carry + picked ))) (PreH22 : (next_carry = (bits ÷ 2 ))) (PreH23 : (0 <= next_carry)) (PreH24 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH25 : (next_carry <= 15)) (PreH26 : (0 <= value)) (PreH27 : (value < 998244353)) (PreH28 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH29 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((count - used ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count - used )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_26 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : (0 <= last_exponent)) (PreH7 : (last_exponent <= 100)) (PreH8 : (0 <= point)) (PreH9 : (point < 998244353)) (PreH10 : (terminal = (last_exponent + 1 ))) (PreH11 : (1 <= terminal)) (PreH12 : (terminal <= 101)) (PreH13 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH14 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH15 : (0 <= exponent)) (PreH16 : (exponent <= last_exponent)) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= (used ÷ 2 ))) (PreH21 : (carry <= 15)) (PreH22 : (0 <= picked)) (PreH23 : (picked <= (count - used ))) (PreH24 : (bits = (carry + picked ))) (PreH25 : (next_carry = (bits ÷ 2 ))) (PreH26 : (0 <= next_carry)) (PreH27 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH28 : (next_carry <= 15)) (PreH29 : (0 <= value)) (PreH30 : (value < 998244353)) (PreH31 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH32 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((used + picked ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + picked )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_27 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : (0 <= last_exponent)) (PreH7 : (last_exponent <= 100)) (PreH8 : (0 <= point)) (PreH9 : (point < 998244353)) (PreH10 : (terminal = (last_exponent + 1 ))) (PreH11 : (1 <= terminal)) (PreH12 : (terminal <= 101)) (PreH13 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH14 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH15 : (0 <= exponent)) (PreH16 : (exponent <= last_exponent)) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= (used ÷ 2 ))) (PreH21 : (carry <= 15)) (PreH22 : (0 <= picked)) (PreH23 : (picked <= (count - used ))) (PreH24 : (bits = (carry + picked ))) (PreH25 : (next_carry = (bits ÷ 2 ))) (PreH26 : (0 <= next_carry)) (PreH27 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH28 : (next_carry <= 15)) (PreH29 : (0 <= value)) (PreH30 : (value < 998244353)) (PreH31 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH32 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((exponent + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (exponent + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_28 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : (0 <= last_exponent)) (PreH7 : (last_exponent <= 100)) (PreH8 : (0 <= point)) (PreH9 : (point < 998244353)) (PreH10 : (terminal = (last_exponent + 1 ))) (PreH11 : (1 <= terminal)) (PreH12 : (terminal <= 101)) (PreH13 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH14 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH15 : (0 <= exponent)) (PreH16 : (exponent <= last_exponent)) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= (used ÷ 2 ))) (PreH21 : (carry <= 15)) (PreH22 : (0 <= picked)) (PreH23 : (picked <= (count - used ))) (PreH24 : (bits = (carry + picked ))) (PreH25 : (next_carry = (bits ÷ 2 ))) (PreH26 : (0 <= next_carry)) (PreH27 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH28 : (next_carry <= 15)) (PreH29 : (0 <= value)) (PreH30 : (value < 998244353)) (PreH31 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH32 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_29 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : (0 <= last_exponent)) (PreH10 : (last_exponent <= 100)) (PreH11 : (0 <= point)) (PreH12 : (point < 998244353)) (PreH13 : (terminal = (last_exponent + 1 ))) (PreH14 : (1 <= terminal)) (PreH15 : (terminal <= 101)) (PreH16 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH17 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH18 : (0 <= exponent)) (PreH19 : (exponent <= last_exponent)) (PreH20 : (0 <= used)) (PreH21 : (used <= count)) (PreH22 : (0 <= carry)) (PreH23 : (carry <= (used ÷ 2 ))) (PreH24 : (carry <= 15)) (PreH25 : (0 <= picked)) (PreH26 : (picked <= (count - used ))) (PreH27 : (bits = (carry + picked ))) (PreH28 : (next_carry = (bits ÷ 2 ))) (PreH29 : (0 <= next_carry)) (PreH30 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH31 : (next_carry <= 15)) (PreH32 : (0 <= value)) (PreH33 : (value < 998244353)) (PreH34 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH35 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |-> retval_2)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((bits <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_30 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : (0 <= last_exponent)) (PreH10 : (last_exponent <= 100)) (PreH11 : (0 <= point)) (PreH12 : (point < 998244353)) (PreH13 : (terminal = (last_exponent + 1 ))) (PreH14 : (1 <= terminal)) (PreH15 : (terminal <= 101)) (PreH16 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH17 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH18 : (0 <= exponent)) (PreH19 : (exponent <= last_exponent)) (PreH20 : (0 <= used)) (PreH21 : (used <= count)) (PreH22 : (0 <= carry)) (PreH23 : (carry <= (used ÷ 2 ))) (PreH24 : (carry <= 15)) (PreH25 : (0 <= picked)) (PreH26 : (picked <= (count - used ))) (PreH27 : (bits = (carry + picked ))) (PreH28 : (next_carry = (bits ÷ 2 ))) (PreH29 : (0 <= next_carry)) (PreH30 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH31 : (next_carry <= 15)) (PreH32 : (0 <= value)) (PreH33 : (value < 998244353)) (PreH34 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH35 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |-> retval_2)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition evaluate_sequence_polynomial_safety_wit_31 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (1 <= count)) (PreH8 : (count <= 30)) (PreH9 : (0 <= last_exponent)) (PreH10 : (last_exponent <= 100)) (PreH11 : (0 <= point)) (PreH12 : (point < 998244353)) (PreH13 : (terminal = (last_exponent + 1 ))) (PreH14 : (1 <= terminal)) (PreH15 : (terminal <= 101)) (PreH16 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH17 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH18 : (0 <= exponent)) (PreH19 : (exponent <= last_exponent)) (PreH20 : (0 <= used)) (PreH21 : (used <= count)) (PreH22 : (0 <= carry)) (PreH23 : (carry <= (used ÷ 2 ))) (PreH24 : (carry <= 15)) (PreH25 : (0 <= picked)) (PreH26 : (picked <= (count - used ))) (PreH27 : (bits = (carry + picked ))) (PreH28 : (next_carry = (bits ÷ 2 ))) (PreH29 : (0 <= next_carry)) (PreH30 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH31 : (next_carry <= 15)) (PreH32 : (0 <= value)) (PreH33 : (value < 998244353)) (PreH34 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH35 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |-> retval_2)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_32 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_4 = ((value + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval_2 * point ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : ((bits % ( 2 ) ) <> 0)) (PreH8 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 998244353)) (PreH11 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 998244353)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (0 <= point)) (PreH19 : (point < 998244353)) (PreH20 : (terminal = (last_exponent + 1 ))) (PreH21 : (1 <= terminal)) (PreH22 : (terminal <= 101)) (PreH23 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH24 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH25 : (0 <= exponent)) (PreH26 : (exponent <= last_exponent)) (PreH27 : (0 <= used)) (PreH28 : (used <= count)) (PreH29 : (0 <= carry)) (PreH30 : (carry <= (used ÷ 2 ))) (PreH31 : (carry <= 15)) (PreH32 : (0 <= picked)) (PreH33 : (picked <= (count - used ))) (PreH34 : (bits = (carry + picked ))) (PreH35 : (next_carry = (bits ÷ 2 ))) (PreH36 : (0 <= next_carry)) (PreH37 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH38 : (next_carry <= 15)) (PreH39 : (0 <= value)) (PreH40 : (value < 998244353)) (PreH41 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH42 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> retval_4)
|--
  “ ((picked + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (picked + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_33 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_4 = ((value + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval_2 * point ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : ((bits % ( 2 ) ) <> 0)) (PreH8 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 998244353)) (PreH11 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 998244353)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (0 <= point)) (PreH19 : (point < 998244353)) (PreH20 : (terminal = (last_exponent + 1 ))) (PreH21 : (1 <= terminal)) (PreH22 : (terminal <= 101)) (PreH23 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH24 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH25 : (0 <= exponent)) (PreH26 : (exponent <= last_exponent)) (PreH27 : (0 <= used)) (PreH28 : (used <= count)) (PreH29 : (0 <= carry)) (PreH30 : (carry <= (used ÷ 2 ))) (PreH31 : (carry <= 15)) (PreH32 : (0 <= picked)) (PreH33 : (picked <= (count - used ))) (PreH34 : (bits = (carry + picked ))) (PreH35 : (next_carry = (bits ÷ 2 ))) (PreH36 : (0 <= next_carry)) (PreH37 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH38 : (next_carry <= 15)) (PreH39 : (0 <= value)) (PreH40 : (value < 998244353)) (PreH41 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH42 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> retval_4)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_34 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_3 = ((value + retval_2 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : ((bits % ( 2 ) ) = 0)) (PreH5 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 998244353)) (PreH8 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 998244353)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (0 <= point)) (PreH16 : (point < 998244353)) (PreH17 : (terminal = (last_exponent + 1 ))) (PreH18 : (1 <= terminal)) (PreH19 : (terminal <= 101)) (PreH20 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH21 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH22 : (0 <= exponent)) (PreH23 : (exponent <= last_exponent)) (PreH24 : (0 <= used)) (PreH25 : (used <= count)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= (used ÷ 2 ))) (PreH28 : (carry <= 15)) (PreH29 : (0 <= picked)) (PreH30 : (picked <= (count - used ))) (PreH31 : (bits = (carry + picked ))) (PreH32 : (next_carry = (bits ÷ 2 ))) (PreH33 : (0 <= next_carry)) (PreH34 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH35 : (next_carry <= 15)) (PreH36 : (0 <= value)) (PreH37 : (value < 998244353)) (PreH38 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH39 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> retval_3)
|--
  “ ((picked + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (picked + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_35 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_3 = ((value + retval_2 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : ((bits % ( 2 ) ) = 0)) (PreH5 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 998244353)) (PreH8 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 998244353)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (0 <= point)) (PreH16 : (point < 998244353)) (PreH17 : (terminal = (last_exponent + 1 ))) (PreH18 : (1 <= terminal)) (PreH19 : (terminal <= 101)) (PreH20 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH21 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH22 : (0 <= exponent)) (PreH23 : (exponent <= last_exponent)) (PreH24 : (0 <= used)) (PreH25 : (used <= count)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= (used ÷ 2 ))) (PreH28 : (carry <= 15)) (PreH29 : (0 <= picked)) (PreH30 : (picked <= (count - used ))) (PreH31 : (bits = (carry + picked ))) (PreH32 : (next_carry = (bits ÷ 2 ))) (PreH33 : (0 <= next_carry)) (PreH34 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH35 : (next_carry <= 15)) (PreH36 : (0 <= value)) (PreH37 : (value < 998244353)) (PreH38 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH39 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "value" ) )) # Int  |-> retval_3)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_36 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (picked > (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full (evaluations + (exponent * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (value) ((Znth used (Znth exponent table inhabitant) inhabitant)))) ((Znth exponent table inhabitant))) )
  **  (IntArray3.missing_i evaluations exponent 0 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ ((carry + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (carry + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_37 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (picked > (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full (evaluations + (exponent * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (value) ((Znth used (Znth exponent table inhabitant) inhabitant)))) ((Znth exponent table inhabitant))) )
  **  (IntArray3.missing_i evaluations exponent 0 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_38 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_39 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_40 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ ((exponent - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (exponent - 1 )) ”
.

Definition evaluate_sequence_polynomial_safety_wit_41 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_sequence_polynomial_safety_wit_42 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_43 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_safety_wit_44 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_sequence_polynomial_entail_wit_1 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH8 : (WeightPowerTableConsistent power_values last_exponent count )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ ((last_exponent + 1 ) = (last_exponent + 1 )) ”
  &&  “ (1 <= (last_exponent + 1 )) ”
  &&  “ ((last_exponent + 1 ) <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (last_exponent + 1 ) 0 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (point: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH8 : (WeightPowerTableConsistent power_values last_exponent count )),
  TT && emp 
|--
  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (last_exponent + 1 ) 0 0 ) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_1_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (point: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH8 : (WeightPowerTableConsistent power_values last_exponent count )),
  (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (last_exponent + 1 ) 0 0 )
.

Definition evaluate_sequence_polynomial_entail_wit_2 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((used ÷ 2 ) + 1 )) ”
  &&  “ (0 <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  TT && emp 
|--
  “ (0 <= ((used ÷ 2 ) + 1 )) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_2_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  (0 <= ((used ÷ 2 ) + 1 ))
.

Definition evaluate_sequence_polynomial_entail_wit_3_1 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z) (retval: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval = (CarryBitsEvaluation (carry) (point)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (used = count)) (PreH5 : (carry <= (used ÷ 2 ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 30)) (PreH8 : (0 <= last_exponent)) (PreH9 : (last_exponent <= 100)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (terminal = (last_exponent + 1 ))) (PreH13 : (1 <= terminal)) (PreH14 : (terminal <= 101)) (PreH15 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH16 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH21 : (carry <= 16)) (PreH22 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (retval) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= (carry + 1 )) ”
  &&  “ ((carry + 1 ) <= ((used ÷ 2 ) + 1 )) ”
  &&  “ ((carry + 1 ) <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used (carry + 1 ) ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z) (retval: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval = (CarryBitsEvaluation (carry) (point)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (used = count)) (PreH5 : (carry <= (used ÷ 2 ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 30)) (PreH8 : (0 <= last_exponent)) (PreH9 : (last_exponent <= 100)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (terminal = (last_exponent + 1 ))) (PreH13 : (1 <= terminal)) (PreH14 : (terminal <= 101)) (PreH15 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH16 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH21 : (carry <= 16)) (PreH22 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (retval) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= (carry + 1 )) ”
  &&  “ ((carry + 1 ) <= ((used ÷ 2 ) + 1 )) ”
  &&  “ ((carry + 1 ) <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used (carry + 1 ) ) ”
  &&  (IntArray3.full evaluations 102 31 31 table_2 )
).

Definition evaluate_sequence_polynomial_entail_wit_3_2 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (used <> count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (0) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= (carry + 1 )) ”
  &&  “ ((carry + 1 ) <= ((used ÷ 2 ) + 1 )) ”
  &&  “ ((carry + 1 ) <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used (carry + 1 ) ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (used <> count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full (evaluations + (terminal * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (0) ((Znth used (Znth terminal table inhabitant) inhabitant)))) ((Znth terminal table inhabitant))) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= (carry + 1 )) ”
  &&  “ ((carry + 1 ) <= ((used ÷ 2 ) + 1 )) ”
  &&  “ ((carry + 1 ) <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used (carry + 1 ) ) ”
  &&  (IntArray3.full evaluations 102 31 31 table_2 )
).

Definition evaluate_sequence_polynomial_entail_wit_4 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= count)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH17 : (carry <= 16)) (PreH18 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (count + 1 )) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal (used + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= count)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH17 : (carry <= 16)) (PreH18 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  TT && emp 
|--
  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (last_exponent + 1 ) (used + 1 ) 0 ) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_4_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= count)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH17 : (carry <= 16)) (PreH18 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (last_exponent + 1 ) (used + 1 ) 0 )
.

Definition evaluate_sequence_polynomial_entail_wit_5 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ ((-1) <= last_exponent) ”
  &&  “ (last_exponent <= last_exponent) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) last_exponent 0 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  TT && emp 
|--
  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) last_exponent 0 0 ) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_5_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= used)) (PreH14 : (used <= (count + 1 ))) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used 0 )),
  (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) last_exponent 0 0 )
.

Definition evaluate_sequence_polynomial_entail_wit_6 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  (PreH1 : (exponent >= 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
.

Definition evaluate_sequence_polynomial_entail_wit_7 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((used ÷ 2 ) + 1 )) ”
  &&  “ (0 <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  TT && emp 
|--
  “ (0 <= ((used ÷ 2 ) + 1 )) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_7_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  (0 <= ((used ÷ 2 ) + 1 ))
.

Definition evaluate_sequence_polynomial_entail_wit_8 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((count - used ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (0 = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (0))) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  TT && emp 
|--
  “ (0 = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (0))) ”
  &&  “ (carry <= 15) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_8_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (0 = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (0)))
.

Definition evaluate_sequence_polynomial_entail_wit_8_split_goal_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (carry <= 15)
.

Definition evaluate_sequence_polynomial_entail_wit_9 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ ((carry + picked ) = (carry + picked )) ”
  &&  “ (((carry + picked ) ÷ 2 ) = ((carry + picked ) ÷ 2 )) ”
  &&  “ (0 <= ((carry + picked ) ÷ 2 )) ”
  &&  “ (((carry + picked ) ÷ 2 ) <= ((used + picked ) ÷ 2 )) ”
  &&  “ (((carry + picked ) ÷ 2 ) <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  TT && emp 
|--
  “ (((carry + picked ) ÷ 2 ) <= 15) ”
  &&  “ (((carry + picked ) ÷ 2 ) <= ((used + picked ) ÷ 2 )) ”
  &&  “ (0 <= ((carry + picked ) ÷ 2 )) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_9_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (((carry + picked ) ÷ 2 ) <= 15)
.

Definition evaluate_sequence_polynomial_entail_wit_9_split_goal_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (((carry + picked ) ÷ 2 ) <= ((used + picked ) ÷ 2 ))
.

Definition evaluate_sequence_polynomial_entail_wit_9_split_goal_3 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  (PreH1 : (picked <= (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (0 <= ((carry + picked ) ÷ 2 ))
.

Definition evaluate_sequence_polynomial_entail_wit_10_1 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_4 = ((value + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval_2 * point ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : ((bits % ( 2 ) ) <> 0)) (PreH8 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 998244353)) (PreH11 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 998244353)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (0 <= point)) (PreH19 : (point < 998244353)) (PreH20 : (terminal = (last_exponent + 1 ))) (PreH21 : (1 <= terminal)) (PreH22 : (terminal <= 101)) (PreH23 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH24 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH25 : (0 <= exponent)) (PreH26 : (exponent <= last_exponent)) (PreH27 : (0 <= used)) (PreH28 : (used <= count)) (PreH29 : (0 <= carry)) (PreH30 : (carry <= (used ÷ 2 ))) (PreH31 : (carry <= 15)) (PreH32 : (0 <= picked)) (PreH33 : (picked <= (count - used ))) (PreH34 : (bits = (carry + picked ))) (PreH35 : (next_carry = (bits ÷ 2 ))) (PreH36 : (0 <= next_carry)) (PreH37 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH38 : (next_carry <= 15)) (PreH39 : (0 <= value)) (PreH40 : (value < 998244353)) (PreH41 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH42 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= (picked + 1 )) ”
  &&  “ ((picked + 1 ) <= ((count - used ) + 1 )) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (retval_4 < 998244353) ”
  &&  “ (retval_4 = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) ((picked + 1 )))) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_4 = ((value + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval_2 * point ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : ((bits % ( 2 ) ) <> 0)) (PreH8 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 998244353)) (PreH11 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 998244353)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (0 <= point)) (PreH19 : (point < 998244353)) (PreH20 : (terminal = (last_exponent + 1 ))) (PreH21 : (1 <= terminal)) (PreH22 : (terminal <= 101)) (PreH23 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH24 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH25 : (0 <= exponent)) (PreH26 : (exponent <= last_exponent)) (PreH27 : (0 <= used)) (PreH28 : (used <= count)) (PreH29 : (0 <= carry)) (PreH30 : (carry <= (used ÷ 2 ))) (PreH31 : (carry <= 15)) (PreH32 : (0 <= picked)) (PreH33 : (picked <= (count - used ))) (PreH34 : (bits = (carry + picked ))) (PreH35 : (next_carry = (bits ÷ 2 ))) (PreH36 : (0 <= next_carry)) (PreH37 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH38 : (next_carry <= 15)) (PreH39 : (0 <= value)) (PreH40 : (value < 998244353)) (PreH41 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH42 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  TT && emp 
|--
  “ (((value + ((retval_2 * point ) % ( 998244353 ) ) ) % ( 998244353 ) ) = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) ((picked + 1 )))) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_10_1_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_4 = ((value + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval_2 * point ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : ((bits % ( 2 ) ) <> 0)) (PreH8 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 998244353)) (PreH11 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 998244353)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (0 <= point)) (PreH19 : (point < 998244353)) (PreH20 : (terminal = (last_exponent + 1 ))) (PreH21 : (1 <= terminal)) (PreH22 : (terminal <= 101)) (PreH23 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH24 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH25 : (0 <= exponent)) (PreH26 : (exponent <= last_exponent)) (PreH27 : (0 <= used)) (PreH28 : (used <= count)) (PreH29 : (0 <= carry)) (PreH30 : (carry <= (used ÷ 2 ))) (PreH31 : (carry <= 15)) (PreH32 : (0 <= picked)) (PreH33 : (picked <= (count - used ))) (PreH34 : (bits = (carry + picked ))) (PreH35 : (next_carry = (bits ÷ 2 ))) (PreH36 : (0 <= next_carry)) (PreH37 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH38 : (next_carry <= 15)) (PreH39 : (0 <= value)) (PreH40 : (value < 998244353)) (PreH41 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH42 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (((value + ((retval_2 * point ) % ( 998244353 ) ) ) % ( 998244353 ) ) = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) ((picked + 1 ))))
.

Definition evaluate_sequence_polynomial_entail_wit_10_2 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_3 = ((value + retval_2 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : ((bits % ( 2 ) ) = 0)) (PreH5 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 998244353)) (PreH8 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 998244353)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (0 <= point)) (PreH16 : (point < 998244353)) (PreH17 : (terminal = (last_exponent + 1 ))) (PreH18 : (1 <= terminal)) (PreH19 : (terminal <= 101)) (PreH20 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH21 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH22 : (0 <= exponent)) (PreH23 : (exponent <= last_exponent)) (PreH24 : (0 <= used)) (PreH25 : (used <= count)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= (used ÷ 2 ))) (PreH28 : (carry <= 15)) (PreH29 : (0 <= picked)) (PreH30 : (picked <= (count - used ))) (PreH31 : (bits = (carry + picked ))) (PreH32 : (next_carry = (bits ÷ 2 ))) (PreH33 : (0 <= next_carry)) (PreH34 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH35 : (next_carry <= 15)) (PreH36 : (0 <= value)) (PreH37 : (value < 998244353)) (PreH38 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH39 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= (picked + 1 )) ”
  &&  “ ((picked + 1 ) <= ((count - used ) + 1 )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ (retval_3 = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) ((picked + 1 )))) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_3 = ((value + retval_2 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : ((bits % ( 2 ) ) = 0)) (PreH5 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 998244353)) (PreH8 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 998244353)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (0 <= point)) (PreH16 : (point < 998244353)) (PreH17 : (terminal = (last_exponent + 1 ))) (PreH18 : (1 <= terminal)) (PreH19 : (terminal <= 101)) (PreH20 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH21 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH22 : (0 <= exponent)) (PreH23 : (exponent <= last_exponent)) (PreH24 : (0 <= used)) (PreH25 : (used <= count)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= (used ÷ 2 ))) (PreH28 : (carry <= 15)) (PreH29 : (0 <= picked)) (PreH30 : (picked <= (count - used ))) (PreH31 : (bits = (carry + picked ))) (PreH32 : (next_carry = (bits ÷ 2 ))) (PreH33 : (0 <= next_carry)) (PreH34 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH35 : (next_carry <= 15)) (PreH36 : (0 <= value)) (PreH37 : (value < 998244353)) (PreH38 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH39 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  TT && emp 
|--
  “ (((value + retval_2 ) % ( 998244353 ) ) = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) ((picked + 1 )))) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_10_2_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_3 = ((value + retval_2 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : ((bits % ( 2 ) ) = 0)) (PreH5 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 998244353)) (PreH8 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 998244353)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (0 <= point)) (PreH16 : (point < 998244353)) (PreH17 : (terminal = (last_exponent + 1 ))) (PreH18 : (1 <= terminal)) (PreH19 : (terminal <= 101)) (PreH20 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH21 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH22 : (0 <= exponent)) (PreH23 : (exponent <= last_exponent)) (PreH24 : (0 <= used)) (PreH25 : (used <= count)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= (used ÷ 2 ))) (PreH28 : (carry <= 15)) (PreH29 : (0 <= picked)) (PreH30 : (picked <= (count - used ))) (PreH31 : (bits = (carry + picked ))) (PreH32 : (next_carry = (bits ÷ 2 ))) (PreH33 : (0 <= next_carry)) (PreH34 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH35 : (next_carry <= 15)) (PreH36 : (0 <= value)) (PreH37 : (value < 998244353)) (PreH38 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH39 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (((value + retval_2 ) % ( 998244353 ) ) = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) ((picked + 1 ))))
.

Definition evaluate_sequence_polynomial_entail_wit_11 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (picked > (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full (evaluations + (exponent * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (value) ((Znth used (Znth exponent table inhabitant) inhabitant)))) ((Znth exponent table inhabitant))) )
  **  (IntArray3.missing_i evaluations exponent 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= (carry + 1 )) ”
  &&  “ ((carry + 1 ) <= ((used ÷ 2 ) + 1 )) ”
  &&  “ ((carry + 1 ) <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used (carry + 1 ) ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (picked > (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full (evaluations + (exponent * (31 * (31 * sizeof(INT))))) 31 31 ((@replace_Znth (@list Z)) (used) (((@replace_Znth Z) (carry) (value) ((Znth used (Znth exponent table inhabitant) inhabitant)))) ((Znth exponent table inhabitant))) )
  **  (IntArray3.missing_i evaluations exponent 0 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= (carry + 1 )) ”
  &&  “ ((carry + 1 ) <= ((used ÷ 2 ) + 1 )) ”
  &&  “ ((carry + 1 ) <= 16) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used (carry + 1 ) ) ”
  &&  (IntArray3.full evaluations 102 31 31 table_2 )
).

Definition evaluate_sequence_polynomial_entail_wit_12 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (count + 1 )) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent (used + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  TT && emp 
|--
  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent (used + 1 ) 0 ) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_12_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z)  (PreH1 : (carry > (used ÷ 2 ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH19 : (carry <= 16)) (PreH20 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent (used + 1 ) 0 )
.

Definition evaluate_sequence_polynomial_entail_wit_13 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ ((-1) <= (exponent - 1 )) ”
  &&  “ ((exponent - 1 ) <= last_exponent) ”
  &&  “ (EvaluationTableProgress table_2 count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (exponent - 1 ) 0 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  TT && emp 
|--
  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (exponent - 1 ) 0 0 ) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_entail_wit_13_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z)  (PreH1 : (used > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= (count + 1 ))) (PreH17 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used 0 )),
  (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) (exponent - 1 ) 0 0 )
.

Definition evaluate_sequence_polynomial_return_wit_1 :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)) = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)) < 998244353) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  TT && emp 
|--
  “ (((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)) = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  emp
).

Definition evaluate_sequence_polynomial_return_wit_1_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  (((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)) < 998244353)
.

Definition evaluate_sequence_polynomial_return_wit_1_split_goal_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  (0 <= ((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)))
.

Definition evaluate_sequence_polynomial_return_wit_1_split_goal_3 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  (((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)) = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))
.

Definition evaluate_sequence_polynomial_partial_solve_wit_1_pure :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (used = count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (carry <= 15) ”
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= INT_MAX)) (PreH2 : (used <= INT_MAX)) (PreH3 : (terminal <= INT_MAX)) (PreH4 : (point <= INT_MAX)) (PreH5 : (last_exponent <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (0 <= INT_MAX)) (PreH8 : (carry >= INT_MIN)) (PreH9 : (used >= INT_MIN)) (PreH10 : (terminal >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (last_exponent >= INT_MIN)) (PreH13 : (count >= INT_MIN)) (PreH14 : (0 >= INT_MIN)) (PreH15 : (used = count)) (PreH16 : (carry <= (used ÷ 2 ))) (PreH17 : (1 <= count)) (PreH18 : (count <= 30)) (PreH19 : (0 <= last_exponent)) (PreH20 : (last_exponent <= 100)) (PreH21 : (0 <= point)) (PreH22 : (point < 998244353)) (PreH23 : (terminal = (last_exponent + 1 ))) (PreH24 : (1 <= terminal)) (PreH25 : (terminal <= 101)) (PreH26 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH27 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH28 : (0 <= used)) (PreH29 : (used <= count)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH32 : (carry <= 16)) (PreH33 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (carry <= 15) ”
).

Definition evaluate_sequence_polynomial_partial_solve_wit_1_pure_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (carry <= INT_MAX)) (PreH2 : (used <= INT_MAX)) (PreH3 : (terminal <= INT_MAX)) (PreH4 : (point <= INT_MAX)) (PreH5 : (last_exponent <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (0 <= INT_MAX)) (PreH8 : (carry >= INT_MIN)) (PreH9 : (used >= INT_MIN)) (PreH10 : (terminal >= INT_MIN)) (PreH11 : (point >= INT_MIN)) (PreH12 : (last_exponent >= INT_MIN)) (PreH13 : (count >= INT_MIN)) (PreH14 : (0 >= INT_MIN)) (PreH15 : (used = count)) (PreH16 : (carry <= (used ÷ 2 ))) (PreH17 : (1 <= count)) (PreH18 : (count <= 30)) (PreH19 : (0 <= last_exponent)) (PreH20 : (last_exponent <= 100)) (PreH21 : (0 <= point)) (PreH22 : (point < 998244353)) (PreH23 : (terminal = (last_exponent + 1 ))) (PreH24 : (1 <= terminal)) (PreH25 : (terminal <= 101)) (PreH26 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH27 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH28 : (0 <= used)) (PreH29 : (used <= count)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH32 : (carry <= 16)) (PreH33 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (carry <= 15) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_1_aux :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  (PreH1 : (used = count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= carry) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (used = count) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= ((used ÷ 2 ) + 1 )) ”
  &&  “ (carry <= 16) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_1 := evaluate_sequence_polynomial_partial_solve_wit_1_pure -> evaluate_sequence_polynomial_partial_solve_wit_1_aux.

Definition evaluate_sequence_polynomial_partial_solve_wit_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z) (retval: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval = (CarryBitsEvaluation (carry) (point)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (used = count)) (PreH5 : (carry <= (used ÷ 2 ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 30)) (PreH8 : (0 <= last_exponent)) (PreH9 : (last_exponent <= 100)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (terminal = (last_exponent + 1 ))) (PreH13 : (1 <= terminal)) (PreH14 : (terminal <= 101)) (PreH15 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH16 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH21 : (carry <= 16)) (PreH22 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (retval = (CarryBitsEvaluation (carry) (point))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (used = count) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= ((used ÷ 2 ) + 1 )) ”
  &&  “ (carry <= 16) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry ) ”
  &&  (((((evaluations + (terminal * (31 * (31 * sizeof(INT))))) + (used * (31 * sizeof(INT)))) + (carry * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ((evaluations + (terminal * (31 * (31 * sizeof(INT))))) + (used * (31 * sizeof(INT)))) carry 0 31 (Znth used (Znth terminal table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (evaluations + (terminal * (31 * (31 * sizeof(INT))))) used 0 31 31 (Znth terminal table inhabitant) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_3 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (used: Z) (carry: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (used <> count)) (PreH2 : (carry <= (used ÷ 2 ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (0 <= point)) (PreH8 : (point < 998244353)) (PreH9 : (terminal = (last_exponent + 1 ))) (PreH10 : (1 <= terminal)) (PreH11 : (terminal <= 101)) (PreH12 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH13 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= ((used ÷ 2 ) + 1 ))) (PreH18 : (carry <= 16)) (PreH19 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (used <> count) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= ((used ÷ 2 ) + 1 )) ”
  &&  “ (carry <= 16) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) terminal used carry ) ”
  &&  (((((evaluations + (terminal * (31 * (31 * sizeof(INT))))) + (used * (31 * sizeof(INT)))) + (carry * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ((evaluations + (terminal * (31 * (31 * sizeof(INT))))) + (used * (31 * sizeof(INT)))) carry 0 31 (Znth used (Znth terminal table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (evaluations + (terminal * (31 * (31 * sizeof(INT))))) used 0 31 31 (Znth terminal table inhabitant) )
  **  (IntArray3.missing_i evaluations terminal 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_4 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= (used ÷ 2 ))) (PreH18 : (carry <= 15)) (PreH19 : (0 <= picked)) (PreH20 : (picked <= (count - used ))) (PreH21 : (bits = (carry + picked ))) (PreH22 : (next_carry = (bits ÷ 2 ))) (PreH23 : (0 <= next_carry)) (PreH24 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH25 : (next_carry <= 15)) (PreH26 : (0 <= value)) (PreH27 : (value < 998244353)) (PreH28 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH29 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  ((((choose + ((count - used ) * (31 * sizeof(INT)))) + (picked * sizeof(INT)))) # Int  |-> ((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)))
  **  (IntArray.missing_i (choose + ((count - used ) * (31 * sizeof(INT)))) picked 0 31 (Znth (count - used ) coefficients inhabitant) )
  **  (IntArray2.missing_i choose (count - used ) 0 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_5 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= (used ÷ 2 ))) (PreH18 : (carry <= 15)) (PreH19 : (0 <= picked)) (PreH20 : (picked <= (count - used ))) (PreH21 : (bits = (carry + picked ))) (PreH22 : (next_carry = (bits ÷ 2 ))) (PreH23 : (0 <= next_carry)) (PreH24 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH25 : (next_carry <= 15)) (PreH26 : (0 <= value)) (PreH27 : (value < 998244353)) (PreH28 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH29 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  ((((powers + (exponent * (31 * sizeof(INT)))) + (picked * sizeof(INT)))) # Int  |-> ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)))
  **  (IntArray.missing_i (powers + (exponent * (31 * sizeof(INT)))) picked 0 31 (Znth exponent power_values inhabitant) )
  **  (IntArray2.missing_i powers exponent 0 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_6_pure :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= (used ÷ 2 ))) (PreH18 : (carry <= 15)) (PreH19 : (0 <= picked)) (PreH20 : (picked <= (count - used ))) (PreH21 : (bits = (carry + picked ))) (PreH22 : (next_carry = (bits ÷ 2 ))) (PreH23 : (0 <= next_carry)) (PreH24 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH25 : (next_carry <= 15)) (PreH26 : (0 <= value)) (PreH27 : (value < 998244353)) (PreH28 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH29 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0))) ”
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (next_carry >= INT_MIN)) (PreH14 : (bits >= INT_MIN)) (PreH15 : (picked >= INT_MIN)) (PreH16 : (carry >= INT_MIN)) (PreH17 : (used >= INT_MIN)) (PreH18 : (exponent >= INT_MIN)) (PreH19 : (terminal >= INT_MIN)) (PreH20 : (point >= INT_MIN)) (PreH21 : (last_exponent >= INT_MIN)) (PreH22 : (count >= INT_MIN)) (PreH23 : (1 <= count)) (PreH24 : (count <= 30)) (PreH25 : (0 <= last_exponent)) (PreH26 : (last_exponent <= 100)) (PreH27 : (0 <= point)) (PreH28 : (point < 998244353)) (PreH29 : (terminal = (last_exponent + 1 ))) (PreH30 : (1 <= terminal)) (PreH31 : (terminal <= 101)) (PreH32 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH33 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH34 : (0 <= exponent)) (PreH35 : (exponent <= last_exponent)) (PreH36 : (0 <= used)) (PreH37 : (used <= count)) (PreH38 : (0 <= carry)) (PreH39 : (carry <= (used ÷ 2 ))) (PreH40 : (carry <= 15)) (PreH41 : (0 <= picked)) (PreH42 : (picked <= (count - used ))) (PreH43 : (bits = (carry + picked ))) (PreH44 : (next_carry = (bits ÷ 2 ))) (PreH45 : (0 <= next_carry)) (PreH46 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH47 : (next_carry <= 15)) (PreH48 : (0 <= value)) (PreH49 : (value < 998244353)) (PreH50 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH51 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= ((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
).

Definition evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (next_carry >= INT_MIN)) (PreH14 : (bits >= INT_MIN)) (PreH15 : (picked >= INT_MIN)) (PreH16 : (carry >= INT_MIN)) (PreH17 : (used >= INT_MIN)) (PreH18 : (exponent >= INT_MIN)) (PreH19 : (terminal >= INT_MIN)) (PreH20 : (point >= INT_MIN)) (PreH21 : (last_exponent >= INT_MIN)) (PreH22 : (count >= INT_MIN)) (PreH23 : (1 <= count)) (PreH24 : (count <= 30)) (PreH25 : (0 <= last_exponent)) (PreH26 : (last_exponent <= 100)) (PreH27 : (0 <= point)) (PreH28 : (point < 998244353)) (PreH29 : (terminal = (last_exponent + 1 ))) (PreH30 : (1 <= terminal)) (PreH31 : (terminal <= 101)) (PreH32 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH33 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH34 : (0 <= exponent)) (PreH35 : (exponent <= last_exponent)) (PreH36 : (0 <= used)) (PreH37 : (used <= count)) (PreH38 : (0 <= carry)) (PreH39 : (carry <= (used ÷ 2 ))) (PreH40 : (carry <= 15)) (PreH41 : (0 <= picked)) (PreH42 : (picked <= (count - used ))) (PreH43 : (bits = (carry + picked ))) (PreH44 : (next_carry = (bits ÷ 2 ))) (PreH45 : (0 <= next_carry)) (PreH46 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH47 : (next_carry <= 15)) (PreH48 : (0 <= value)) (PreH49 : (value < 998244353)) (PreH50 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH51 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= ((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0))) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (next_carry >= INT_MIN)) (PreH14 : (bits >= INT_MIN)) (PreH15 : (picked >= INT_MIN)) (PreH16 : (carry >= INT_MIN)) (PreH17 : (used >= INT_MIN)) (PreH18 : (exponent >= INT_MIN)) (PreH19 : (terminal >= INT_MIN)) (PreH20 : (point >= INT_MIN)) (PreH21 : (last_exponent >= INT_MIN)) (PreH22 : (count >= INT_MIN)) (PreH23 : (1 <= count)) (PreH24 : (count <= 30)) (PreH25 : (0 <= last_exponent)) (PreH26 : (last_exponent <= 100)) (PreH27 : (0 <= point)) (PreH28 : (point < 998244353)) (PreH29 : (terminal = (last_exponent + 1 ))) (PreH30 : (1 <= terminal)) (PreH31 : (terminal <= 101)) (PreH32 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH33 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH34 : (0 <= exponent)) (PreH35 : (exponent <= last_exponent)) (PreH36 : (0 <= used)) (PreH37 : (used <= count)) (PreH38 : (0 <= carry)) (PreH39 : (carry <= (used ÷ 2 ))) (PreH40 : (carry <= 15)) (PreH41 : (0 <= picked)) (PreH42 : (picked <= (count - used ))) (PreH43 : (bits = (carry + picked ))) (PreH44 : (next_carry = (bits ÷ 2 ))) (PreH45 : (0 <= next_carry)) (PreH46 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH47 : (next_carry <= 15)) (PreH48 : (0 <= value)) (PreH49 : (value < 998244353)) (PreH50 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH51 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) < 998244353) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_3 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (next_carry >= INT_MIN)) (PreH14 : (bits >= INT_MIN)) (PreH15 : (picked >= INT_MIN)) (PreH16 : (carry >= INT_MIN)) (PreH17 : (used >= INT_MIN)) (PreH18 : (exponent >= INT_MIN)) (PreH19 : (terminal >= INT_MIN)) (PreH20 : (point >= INT_MIN)) (PreH21 : (last_exponent >= INT_MIN)) (PreH22 : (count >= INT_MIN)) (PreH23 : (1 <= count)) (PreH24 : (count <= 30)) (PreH25 : (0 <= last_exponent)) (PreH26 : (last_exponent <= 100)) (PreH27 : (0 <= point)) (PreH28 : (point < 998244353)) (PreH29 : (terminal = (last_exponent + 1 ))) (PreH30 : (1 <= terminal)) (PreH31 : (terminal <= 101)) (PreH32 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH33 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH34 : (0 <= exponent)) (PreH35 : (exponent <= last_exponent)) (PreH36 : (0 <= used)) (PreH37 : (used <= count)) (PreH38 : (0 <= carry)) (PreH39 : (carry <= (used ÷ 2 ))) (PreH40 : (carry <= 15)) (PreH41 : (0 <= picked)) (PreH42 : (picked <= (count - used ))) (PreH43 : (bits = (carry + picked ))) (PreH44 : (next_carry = (bits ÷ 2 ))) (PreH45 : (0 <= next_carry)) (PreH46 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH47 : (next_carry <= 15)) (PreH48 : (0 <= value)) (PreH49 : (value < 998244353)) (PreH50 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH51 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0))) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_4 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (next_carry >= INT_MIN)) (PreH14 : (bits >= INT_MIN)) (PreH15 : (picked >= INT_MIN)) (PreH16 : (carry >= INT_MIN)) (PreH17 : (used >= INT_MIN)) (PreH18 : (exponent >= INT_MIN)) (PreH19 : (terminal >= INT_MIN)) (PreH20 : (point >= INT_MIN)) (PreH21 : (last_exponent >= INT_MIN)) (PreH22 : (count >= INT_MIN)) (PreH23 : (1 <= count)) (PreH24 : (count <= 30)) (PreH25 : (0 <= last_exponent)) (PreH26 : (last_exponent <= 100)) (PreH27 : (0 <= point)) (PreH28 : (point < 998244353)) (PreH29 : (terminal = (last_exponent + 1 ))) (PreH30 : (1 <= terminal)) (PreH31 : (terminal <= 101)) (PreH32 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH33 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH34 : (0 <= exponent)) (PreH35 : (exponent <= last_exponent)) (PreH36 : (0 <= used)) (PreH37 : (used <= count)) (PreH38 : (0 <= carry)) (PreH39 : (carry <= (used ÷ 2 ))) (PreH40 : (carry <= 15)) (PreH41 : (0 <= picked)) (PreH42 : (picked <= (count - used ))) (PreH43 : (bits = (carry + picked ))) (PreH44 : (next_carry = (bits ÷ 2 ))) (PreH45 : (0 <= next_carry)) (PreH46 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH47 : (next_carry <= 15)) (PreH48 : (0 <= value)) (PreH49 : (value < 998244353)) (PreH50 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH51 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_6_aux :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (0 <= point)) (PreH6 : (point < 998244353)) (PreH7 : (terminal = (last_exponent + 1 ))) (PreH8 : (1 <= terminal)) (PreH9 : (terminal <= 101)) (PreH10 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH11 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= last_exponent)) (PreH14 : (0 <= used)) (PreH15 : (used <= count)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= (used ÷ 2 ))) (PreH18 : (carry <= 15)) (PreH19 : (0 <= picked)) (PreH20 : (picked <= (count - used ))) (PreH21 : (bits = (carry + picked ))) (PreH22 : (next_carry = (bits ÷ 2 ))) (PreH23 : (0 <= next_carry)) (PreH24 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH25 : (next_carry <= 15)) (PreH26 : (0 <= value)) (PreH27 : (value < 998244353)) (PreH28 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH29 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= ((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) < 998244353) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_6 := evaluate_sequence_polynomial_partial_solve_wit_6_pure -> evaluate_sequence_polynomial_partial_solve_wit_6_aux.

Definition evaluate_sequence_polynomial_partial_solve_wit_7 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : (0 <= last_exponent)) (PreH7 : (last_exponent <= 100)) (PreH8 : (0 <= point)) (PreH9 : (point < 998244353)) (PreH10 : (terminal = (last_exponent + 1 ))) (PreH11 : (1 <= terminal)) (PreH12 : (terminal <= 101)) (PreH13 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH14 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH15 : (0 <= exponent)) (PreH16 : (exponent <= last_exponent)) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= (used ÷ 2 ))) (PreH21 : (carry <= 15)) (PreH22 : (0 <= picked)) (PreH23 : (picked <= (count - used ))) (PreH24 : (bits = (carry + picked ))) (PreH25 : (next_carry = (bits ÷ 2 ))) (PreH26 : (0 <= next_carry)) (PreH27 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH28 : (next_carry <= 15)) (PreH29 : (0 <= value)) (PreH30 : (value < 998244353)) (PreH31 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH32 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (((((evaluations + ((exponent + 1 ) * (31 * (31 * sizeof(INT))))) + ((used + picked ) * (31 * sizeof(INT)))) + (next_carry * sizeof(INT)))) # Int  |-> ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((evaluations + ((exponent + 1 ) * (31 * (31 * sizeof(INT))))) + ((used + picked ) * (31 * sizeof(INT)))) next_carry 0 31 (Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (evaluations + ((exponent + 1 ) * (31 * (31 * sizeof(INT))))) (used + picked ) 0 31 31 (Znth (exponent + 1 ) table inhabitant) )
  **  (IntArray3.missing_i evaluations (exponent + 1 ) 0 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_8_pure :=
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : (0 <= last_exponent)) (PreH7 : (last_exponent <= 100)) (PreH8 : (0 <= point)) (PreH9 : (point < 998244353)) (PreH10 : (terminal = (last_exponent + 1 ))) (PreH11 : (1 <= terminal)) (PreH12 : (terminal <= 101)) (PreH13 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH14 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH15 : (0 <= exponent)) (PreH16 : (exponent <= last_exponent)) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= (used ÷ 2 ))) (PreH21 : (carry <= 15)) (PreH22 : (0 <= picked)) (PreH23 : (picked <= (count - used ))) (PreH24 : (bits = (carry + picked ))) (PreH25 : (next_carry = (bits ÷ 2 ))) (PreH26 : (0 <= next_carry)) (PreH27 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH28 : (next_carry <= 15)) (PreH29 : (0 <= value)) (PreH30 : (value < 998244353)) (PreH31 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH32 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (((@Znth Z) ((bits ÷ 2 )) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) < 998244353) ”
  &&  “ (0 <= ((@Znth Z) ((bits ÷ 2 )) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0))) ”
) \/
(
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (value >= INT_MIN)) (PreH14 : (next_carry >= INT_MIN)) (PreH15 : (bits >= INT_MIN)) (PreH16 : (picked >= INT_MIN)) (PreH17 : (carry >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (exponent >= INT_MIN)) (PreH20 : (terminal >= INT_MIN)) (PreH21 : (point >= INT_MIN)) (PreH22 : (last_exponent >= INT_MIN)) (PreH23 : (count >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH26 : (0 <= retval)) (PreH27 : (retval < 998244353)) (PreH28 : (1 <= count)) (PreH29 : (count <= 30)) (PreH30 : (0 <= last_exponent)) (PreH31 : (last_exponent <= 100)) (PreH32 : (0 <= point)) (PreH33 : (point < 998244353)) (PreH34 : (terminal = (last_exponent + 1 ))) (PreH35 : (1 <= terminal)) (PreH36 : (terminal <= 101)) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH39 : (0 <= exponent)) (PreH40 : (exponent <= last_exponent)) (PreH41 : (0 <= used)) (PreH42 : (used <= count)) (PreH43 : (0 <= carry)) (PreH44 : (carry <= (used ÷ 2 ))) (PreH45 : (carry <= 15)) (PreH46 : (0 <= picked)) (PreH47 : (picked <= (count - used ))) (PreH48 : (bits = (carry + picked ))) (PreH49 : (next_carry = (bits ÷ 2 ))) (PreH50 : (0 <= next_carry)) (PreH51 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH52 : (next_carry <= 15)) (PreH53 : (0 <= value)) (PreH54 : (value < 998244353)) (PreH55 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH56 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (0 <= ((@Znth Z) (((carry + picked ) ÷ 2 )) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (((carry + picked ) ÷ 2 )) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) < 998244353) ”
).

Definition evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_1 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (value >= INT_MIN)) (PreH14 : (next_carry >= INT_MIN)) (PreH15 : (bits >= INT_MIN)) (PreH16 : (picked >= INT_MIN)) (PreH17 : (carry >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (exponent >= INT_MIN)) (PreH20 : (terminal >= INT_MIN)) (PreH21 : (point >= INT_MIN)) (PreH22 : (last_exponent >= INT_MIN)) (PreH23 : (count >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH26 : (0 <= retval)) (PreH27 : (retval < 998244353)) (PreH28 : (1 <= count)) (PreH29 : (count <= 30)) (PreH30 : (0 <= last_exponent)) (PreH31 : (last_exponent <= 100)) (PreH32 : (0 <= point)) (PreH33 : (point < 998244353)) (PreH34 : (terminal = (last_exponent + 1 ))) (PreH35 : (1 <= terminal)) (PreH36 : (terminal <= 101)) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH39 : (0 <= exponent)) (PreH40 : (exponent <= last_exponent)) (PreH41 : (0 <= used)) (PreH42 : (used <= count)) (PreH43 : (0 <= carry)) (PreH44 : (carry <= (used ÷ 2 ))) (PreH45 : (carry <= 15)) (PreH46 : (0 <= picked)) (PreH47 : (picked <= (count - used ))) (PreH48 : (bits = (carry + picked ))) (PreH49 : (next_carry = (bits ÷ 2 ))) (PreH50 : (0 <= next_carry)) (PreH51 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH52 : (next_carry <= 15)) (PreH53 : (0 <= value)) (PreH54 : (value < 998244353)) (PreH55 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH56 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (0 <= ((@Znth Z) (((carry + picked ) ÷ 2 )) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0))) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_2 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (value <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (bits <= INT_MAX)) (PreH4 : (picked <= INT_MAX)) (PreH5 : (carry <= INT_MAX)) (PreH6 : (used <= INT_MAX)) (PreH7 : (exponent <= INT_MAX)) (PreH8 : (terminal <= INT_MAX)) (PreH9 : (point <= INT_MAX)) (PreH10 : (last_exponent <= INT_MAX)) (PreH11 : (count <= INT_MAX)) (PreH12 : (retval <= INT_MAX)) (PreH13 : (value >= INT_MIN)) (PreH14 : (next_carry >= INT_MIN)) (PreH15 : (bits >= INT_MIN)) (PreH16 : (picked >= INT_MIN)) (PreH17 : (carry >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (exponent >= INT_MIN)) (PreH20 : (terminal >= INT_MIN)) (PreH21 : (point >= INT_MIN)) (PreH22 : (last_exponent >= INT_MIN)) (PreH23 : (count >= INT_MIN)) (PreH24 : (retval >= INT_MIN)) (PreH25 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH26 : (0 <= retval)) (PreH27 : (retval < 998244353)) (PreH28 : (1 <= count)) (PreH29 : (count <= 30)) (PreH30 : (0 <= last_exponent)) (PreH31 : (last_exponent <= 100)) (PreH32 : (0 <= point)) (PreH33 : (point < 998244353)) (PreH34 : (terminal = (last_exponent + 1 ))) (PreH35 : (1 <= terminal)) (PreH36 : (terminal <= 101)) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH39 : (0 <= exponent)) (PreH40 : (exponent <= last_exponent)) (PreH41 : (0 <= used)) (PreH42 : (used <= count)) (PreH43 : (0 <= carry)) (PreH44 : (carry <= (used ÷ 2 ))) (PreH45 : (carry <= 15)) (PreH46 : (0 <= picked)) (PreH47 : (picked <= (count - used ))) (PreH48 : (bits = (carry + picked ))) (PreH49 : (next_carry = (bits ÷ 2 ))) (PreH50 : (0 <= next_carry)) (PreH51 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH52 : (next_carry <= 15)) (PreH53 : (0 <= value)) (PreH54 : (value < 998244353)) (PreH55 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH56 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "contribution" ) )) # Int  |->_)
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "factor" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "terminal" ) )) # Int  |-> terminal)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "picked" ) )) # Int  |-> picked)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (((@Znth Z) (((carry + picked ) ÷ 2 )) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) < 998244353) ”
.

Definition evaluate_sequence_polynomial_partial_solve_wit_8_aux :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (1 <= count)) (PreH5 : (count <= 30)) (PreH6 : (0 <= last_exponent)) (PreH7 : (last_exponent <= 100)) (PreH8 : (0 <= point)) (PreH9 : (point < 998244353)) (PreH10 : (terminal = (last_exponent + 1 ))) (PreH11 : (1 <= terminal)) (PreH12 : (terminal <= 101)) (PreH13 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH14 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH15 : (0 <= exponent)) (PreH16 : (exponent <= last_exponent)) (PreH17 : (0 <= used)) (PreH18 : (used <= count)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= (used ÷ 2 ))) (PreH21 : (carry <= 15)) (PreH22 : (0 <= picked)) (PreH23 : (picked <= (count - used ))) (PreH24 : (bits = (carry + picked ))) (PreH25 : (next_carry = (bits ÷ 2 ))) (PreH26 : (0 <= next_carry)) (PreH27 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH28 : (next_carry <= 15)) (PreH29 : (0 <= value)) (PreH30 : (value < 998244353)) (PreH31 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH32 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (0 <= ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) < 998244353) ”
  &&  “ (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_8 := evaluate_sequence_polynomial_partial_solve_wit_8_pure -> evaluate_sequence_polynomial_partial_solve_wit_8_aux.

Definition evaluate_sequence_polynomial_partial_solve_wit_9 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : ((bits % ( 2 ) ) <> 0)) (PreH2 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 998244353)) (PreH5 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= last_exponent)) (PreH11 : (last_exponent <= 100)) (PreH12 : (0 <= point)) (PreH13 : (point < 998244353)) (PreH14 : (terminal = (last_exponent + 1 ))) (PreH15 : (1 <= terminal)) (PreH16 : (terminal <= 101)) (PreH17 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH18 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH19 : (0 <= exponent)) (PreH20 : (exponent <= last_exponent)) (PreH21 : (0 <= used)) (PreH22 : (used <= count)) (PreH23 : (0 <= carry)) (PreH24 : (carry <= (used ÷ 2 ))) (PreH25 : (carry <= 15)) (PreH26 : (0 <= picked)) (PreH27 : (picked <= (count - used ))) (PreH28 : (bits = (carry + picked ))) (PreH29 : (next_carry = (bits ÷ 2 ))) (PreH30 : (0 <= next_carry)) (PreH31 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH32 : (next_carry <= 15)) (PreH33 : (0 <= value)) (PreH34 : (value < 998244353)) (PreH35 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH36 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ ((bits % ( 2 ) ) <> 0) ”
  &&  “ (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_10 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (retval_3 = ((retval_2 * point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : ((bits % ( 2 ) ) <> 0)) (PreH5 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 998244353)) (PreH8 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 998244353)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (0 <= point)) (PreH16 : (point < 998244353)) (PreH17 : (terminal = (last_exponent + 1 ))) (PreH18 : (1 <= terminal)) (PreH19 : (terminal <= 101)) (PreH20 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH21 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH22 : (0 <= exponent)) (PreH23 : (exponent <= last_exponent)) (PreH24 : (0 <= used)) (PreH25 : (used <= count)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= (used ÷ 2 ))) (PreH28 : (carry <= 15)) (PreH29 : (0 <= picked)) (PreH30 : (picked <= (count - used ))) (PreH31 : (bits = (carry + picked ))) (PreH32 : (next_carry = (bits ÷ 2 ))) (PreH33 : (0 <= next_carry)) (PreH34 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH35 : (next_carry <= 15)) (PreH36 : (0 <= value)) (PreH37 : (value < 998244353)) (PreH38 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH39 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ (retval_3 = ((retval_2 * point ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ ((bits % ( 2 ) ) <> 0) ”
  &&  “ (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_11 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (bits: Z) (next_carry: Z) (value: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : ((bits % ( 2 ) ) = 0)) (PreH2 : (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 998244353)) (PreH5 : (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) ))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= last_exponent)) (PreH11 : (last_exponent <= 100)) (PreH12 : (0 <= point)) (PreH13 : (point < 998244353)) (PreH14 : (terminal = (last_exponent + 1 ))) (PreH15 : (1 <= terminal)) (PreH16 : (terminal <= 101)) (PreH17 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH18 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH19 : (0 <= exponent)) (PreH20 : (exponent <= last_exponent)) (PreH21 : (0 <= used)) (PreH22 : (used <= count)) (PreH23 : (0 <= carry)) (PreH24 : (carry <= (used ÷ 2 ))) (PreH25 : (carry <= 15)) (PreH26 : (0 <= picked)) (PreH27 : (picked <= (count - used ))) (PreH28 : (bits = (carry + picked ))) (PreH29 : (next_carry = (bits ÷ 2 ))) (PreH30 : (0 <= next_carry)) (PreH31 : (next_carry <= ((used + picked ) ÷ 2 ))) (PreH32 : (next_carry <= 15)) (PreH33 : (0 <= value)) (PreH34 : (value < 998244353)) (PreH35 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH36 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
|--
  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ ((bits % ( 2 ) ) = 0) ”
  &&  “ (retval_2 = ((retval * ((@Znth Z) (next_carry) ((Znth (used + picked ) (Znth (exponent + 1 ) table inhabitant) inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = ((((@Znth Z) (picked) ((Znth (count - used ) coefficients inhabitant)) (0)) * ((@Znth Z) (picked) ((Znth exponent power_values inhabitant)) (0)) ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= (count - used )) ”
  &&  “ (bits = (carry + picked )) ”
  &&  “ (next_carry = (bits ÷ 2 )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= ((used + picked ) ÷ 2 )) ”
  &&  “ (next_carry <= 15) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_12 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z) (used: Z) (carry: Z) (picked: Z) (value: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (picked > (count - used ))) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (0 <= used)) (PreH16 : (used <= count)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= (used ÷ 2 ))) (PreH19 : (carry <= 15)) (PreH20 : (0 <= picked)) (PreH21 : (picked <= ((count - used ) + 1 ))) (PreH22 : (0 <= value)) (PreH23 : (value < 998244353)) (PreH24 : (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked)))) (PreH25 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (picked > (count - used )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= count) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= (used ÷ 2 )) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= picked) ”
  &&  “ (picked <= ((count - used ) + 1 )) ”
  &&  “ (0 <= value) ”
  &&  “ (value < 998244353) ”
  &&  “ (value = (ChoiceSumPrefix (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (exponent) (used) (carry) (picked))) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent used carry ) ”
  &&  (((((evaluations + (exponent * (31 * (31 * sizeof(INT))))) + (used * (31 * sizeof(INT)))) + (carry * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ((evaluations + (exponent * (31 * (31 * sizeof(INT))))) + (used * (31 * sizeof(INT)))) carry 0 31 (Znth used (Znth exponent table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (evaluations + (exponent * (31 * (31 * sizeof(INT))))) used 0 31 31 (Znth exponent table inhabitant) )
  **  (IntArray3.missing_i evaluations exponent 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
.

Definition evaluate_sequence_polynomial_partial_solve_wit_13 :=
forall (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (count: Z) (last_exponent: Z) (point: Z) (choose: Z) (powers: Z) (evaluations: Z) (table: (@list (@list (@list Z)))) (terminal: Z) (exponent: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (exponent < 0)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (0 <= point)) (PreH7 : (point < 998244353)) (PreH8 : (terminal = (last_exponent + 1 ))) (PreH9 : (1 <= terminal)) (PreH10 : (terminal <= 101)) (PreH11 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH12 : (WeightPowerTableConsistent power_values last_exponent count )) (PreH13 : ((-1) <= exponent)) (PreH14 : (exponent <= last_exponent)) (PreH15 : (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (exponent < 0) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (terminal = (last_exponent + 1 )) ”
  &&  “ (1 <= terminal) ”
  &&  “ (terminal <= 101) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ ((-1) <= exponent) ”
  &&  “ (exponent <= last_exponent) ”
  &&  “ (EvaluationTableProgress table count last_exponent point (EvaluationWeights (power_values) (last_exponent)) exponent 0 0 ) ”
  &&  (((((evaluations + (0 * (31 * (31 * sizeof(INT))))) + (0 * (31 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth 0 (Znth 0 table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((evaluations + (0 * (31 * (31 * sizeof(INT))))) + (0 * (31 * sizeof(INT)))) 0 0 31 (Znth 0 (Znth 0 table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (evaluations + (0 * (31 * (31 * sizeof(INT))))) 0 0 31 31 (Znth 0 table inhabitant) )
  **  (IntArray3.missing_i evaluations 0 0 102 31 31 table )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
.

(*----- Function evaluate_degree_filter -----*)

Definition evaluate_degree_filter_safety_wit_1 :=
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_degree_filter_safety_wit_2 :=
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  ((( &( "power" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_degree_filter_safety_wit_3 :=
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  ((( &( "degree" ) )) # Int  |->_)
  **  ((( &( "power" ) )) # Int  |-> 1)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition evaluate_degree_filter_safety_wit_4 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((power * inverse_point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (degree <= limit)) (PreH8 : (1 <= limit)) (PreH9 : (limit <= 30)) (PreH10 : (0 <= degree)) (PreH11 : (degree <= (limit + 1 ))) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= power)) (PreH15 : (power < 998244353)) (PreH16 : (0 <= total)) (PreH17 : (total < 998244353)) (PreH18 : (power = (ModPower (inverse_point) (degree)))) (PreH19 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "degree" ) )) # Int  |-> degree)
  **  ((( &( "power" ) )) # Int  |-> retval_2)
  **  ((( &( "total" ) )) # Int  |-> retval)
|--
  “ ((degree + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (degree + 1 )) ”
.

Definition evaluate_degree_filter_safety_wit_5 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((power * inverse_point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (degree <= limit)) (PreH8 : (1 <= limit)) (PreH9 : (limit <= 30)) (PreH10 : (0 <= degree)) (PreH11 : (degree <= (limit + 1 ))) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= power)) (PreH15 : (power < 998244353)) (PreH16 : (0 <= total)) (PreH17 : (total < 998244353)) (PreH18 : (power = (ModPower (inverse_point) (degree)))) (PreH19 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "degree" ) )) # Int  |-> degree)
  **  ((( &( "power" ) )) # Int  |-> retval_2)
  **  ((( &( "total" ) )) # Int  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition evaluate_degree_filter_entail_wit_1 :=
(
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  TT && emp 
|--
  “ (1 <= limit) ”
  &&  “ (limit <= 30) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (limit + 1 )) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 998244353) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (1 = (ModPower (inverse_point) (0))) ”
  &&  “ (0 = (DegreeFilterPrefix (0) (inverse_point))) ”
  &&  emp
) \/
(
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  TT && emp 
|--
  “ (0 = (DegreeFilterPrefix (0) (inverse_point))) ”
  &&  “ (1 = (ModPower (inverse_point) (0))) ”
  &&  emp
).

Definition evaluate_degree_filter_entail_wit_1_split_goal_1 :=
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  (0 = (DegreeFilterPrefix (0) (inverse_point)))
.

Definition evaluate_degree_filter_entail_wit_1_split_goal_2 :=
forall (limit: Z) (inverse_point: Z)  (PreH1 : (1 <= limit)) (PreH2 : (limit <= 30)) (PreH3 : (0 <= inverse_point)) (PreH4 : (inverse_point < 998244353)),
  (1 = (ModPower (inverse_point) (0)))
.

Definition evaluate_degree_filter_entail_wit_2 :=
(
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((power * inverse_point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (degree <= limit)) (PreH8 : (1 <= limit)) (PreH9 : (limit <= 30)) (PreH10 : (0 <= degree)) (PreH11 : (degree <= (limit + 1 ))) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= power)) (PreH15 : (power < 998244353)) (PreH16 : (0 <= total)) (PreH17 : (total < 998244353)) (PreH18 : (power = (ModPower (inverse_point) (degree)))) (PreH19 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  TT && emp 
|--
  “ (1 <= limit) ”
  &&  “ (limit <= 30) ”
  &&  “ (0 <= (degree + 1 )) ”
  &&  “ ((degree + 1 ) <= (limit + 1 )) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (retval_2 = (ModPower (inverse_point) ((degree + 1 )))) ”
  &&  “ (retval = (DegreeFilterPrefix ((degree + 1 )) (inverse_point))) ”
  &&  emp
) \/
(
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((power * inverse_point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (degree <= limit)) (PreH8 : (1 <= limit)) (PreH9 : (limit <= 30)) (PreH10 : (0 <= degree)) (PreH11 : (degree <= (limit + 1 ))) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= power)) (PreH15 : (power < 998244353)) (PreH16 : (0 <= total)) (PreH17 : (total < 998244353)) (PreH18 : (power = (ModPower (inverse_point) (degree)))) (PreH19 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  TT && emp 
|--
  “ (((total + power ) % ( 998244353 ) ) = (DegreeFilterPrefix ((degree + 1 )) (inverse_point))) ”
  &&  “ (((power * inverse_point ) % ( 998244353 ) ) = (ModPower (inverse_point) ((degree + 1 )))) ”
  &&  emp
).

Definition evaluate_degree_filter_entail_wit_2_split_goal_1 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((power * inverse_point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (degree <= limit)) (PreH8 : (1 <= limit)) (PreH9 : (limit <= 30)) (PreH10 : (0 <= degree)) (PreH11 : (degree <= (limit + 1 ))) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= power)) (PreH15 : (power < 998244353)) (PreH16 : (0 <= total)) (PreH17 : (total < 998244353)) (PreH18 : (power = (ModPower (inverse_point) (degree)))) (PreH19 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  (((total + power ) % ( 998244353 ) ) = (DegreeFilterPrefix ((degree + 1 )) (inverse_point)))
.

Definition evaluate_degree_filter_entail_wit_2_split_goal_2 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((power * inverse_point ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (degree <= limit)) (PreH8 : (1 <= limit)) (PreH9 : (limit <= 30)) (PreH10 : (0 <= degree)) (PreH11 : (degree <= (limit + 1 ))) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= power)) (PreH15 : (power < 998244353)) (PreH16 : (0 <= total)) (PreH17 : (total < 998244353)) (PreH18 : (power = (ModPower (inverse_point) (degree)))) (PreH19 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  (((power * inverse_point ) % ( 998244353 ) ) = (ModPower (inverse_point) ((degree + 1 ))))
.

Definition evaluate_degree_filter_return_wit_1 :=
(
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z)  (PreH1 : (degree > limit)) (PreH2 : (1 <= limit)) (PreH3 : (limit <= 30)) (PreH4 : (0 <= degree)) (PreH5 : (degree <= (limit + 1 ))) (PreH6 : (0 <= inverse_point)) (PreH7 : (inverse_point < 998244353)) (PreH8 : (0 <= power)) (PreH9 : (power < 998244353)) (PreH10 : (0 <= total)) (PreH11 : (total < 998244353)) (PreH12 : (power = (ModPower (inverse_point) (degree)))) (PreH13 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  TT && emp 
|--
  “ (total = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  emp
) \/
(
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z)  (PreH1 : (degree > limit)) (PreH2 : (1 <= limit)) (PreH3 : (limit <= 30)) (PreH4 : (0 <= degree)) (PreH5 : (degree <= (limit + 1 ))) (PreH6 : (0 <= inverse_point)) (PreH7 : (inverse_point < 998244353)) (PreH8 : (0 <= power)) (PreH9 : (power < 998244353)) (PreH10 : (0 <= total)) (PreH11 : (total < 998244353)) (PreH12 : (power = (ModPower (inverse_point) (degree)))) (PreH13 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  TT && emp 
|--
  “ (total = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  emp
).

Definition evaluate_degree_filter_return_wit_1_split_goal_1 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z)  (PreH1 : (degree > limit)) (PreH2 : (1 <= limit)) (PreH3 : (limit <= 30)) (PreH4 : (0 <= degree)) (PreH5 : (degree <= (limit + 1 ))) (PreH6 : (0 <= inverse_point)) (PreH7 : (inverse_point < 998244353)) (PreH8 : (0 <= power)) (PreH9 : (power < 998244353)) (PreH10 : (0 <= total)) (PreH11 : (total < 998244353)) (PreH12 : (power = (ModPower (inverse_point) (degree)))) (PreH13 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  (total = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))
.

Definition evaluate_degree_filter_partial_solve_wit_1 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z)  (PreH1 : (degree <= limit)) (PreH2 : (1 <= limit)) (PreH3 : (limit <= 30)) (PreH4 : (0 <= degree)) (PreH5 : (degree <= (limit + 1 ))) (PreH6 : (0 <= inverse_point)) (PreH7 : (inverse_point < 998244353)) (PreH8 : (0 <= power)) (PreH9 : (power < 998244353)) (PreH10 : (0 <= total)) (PreH11 : (total < 998244353)) (PreH12 : (power = (ModPower (inverse_point) (degree)))) (PreH13 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  TT && emp 
|--
  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (0 <= power) ”
  &&  “ (power < 998244353) ”
  &&  “ (degree <= limit) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 30) ”
  &&  “ (0 <= degree) ”
  &&  “ (degree <= (limit + 1 )) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= power) ”
  &&  “ (power < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (power = (ModPower (inverse_point) (degree))) ”
  &&  “ (total = (DegreeFilterPrefix (degree) (inverse_point))) ”
  &&  emp
.

Definition evaluate_degree_filter_partial_solve_wit_2 :=
forall (limit: Z) (inverse_point: Z) (degree: Z) (power: Z) (total: Z) (retval: Z)  (PreH1 : (retval = ((total + power ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (degree <= limit)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 30)) (PreH7 : (0 <= degree)) (PreH8 : (degree <= (limit + 1 ))) (PreH9 : (0 <= inverse_point)) (PreH10 : (inverse_point < 998244353)) (PreH11 : (0 <= power)) (PreH12 : (power < 998244353)) (PreH13 : (0 <= total)) (PreH14 : (total < 998244353)) (PreH15 : (power = (ModPower (inverse_point) (degree)))) (PreH16 : (total = (DegreeFilterPrefix (degree) (inverse_point)))),
  TT && emp 
|--
  “ (0 <= power) ”
  &&  “ (power < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (retval = ((total + power ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (degree <= limit) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 30) ”
  &&  “ (0 <= degree) ”
  &&  “ (degree <= (limit + 1 )) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= power) ”
  &&  “ (power < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (power = (ModPower (inverse_point) (degree))) ”
  &&  “ (total = (DegreeFilterPrefix (degree) (inverse_point))) ”
  &&  emp
.

(*----- Function valid_sequence_weight -----*)

Definition valid_sequence_weight_safety_wit_1 :=
forall (values: (@list Z)) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  ((( &( "point" ) )) # Int  |->_)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition valid_sequence_weight_safety_wit_2 :=
forall (values: (@list Z)) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  ((( &( "inverse_point" ) )) # Int  |->_)
  **  ((( &( "point" ) )) # Int  |-> 1)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition valid_sequence_weight_safety_wit_3 :=
forall (values: (@list Z)) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "inverse_point" ) )) # Int  |-> 1)
  **  ((( &( "point" ) )) # Int  |-> 1)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition valid_sequence_weight_safety_wit_4 :=
forall (values: (@list Z)) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "inverse_point" ) )) # Int  |-> 1)
  **  ((( &( "point" ) )) # Int  |-> 1)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition valid_sequence_weight_safety_wit_5 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= count)) (PreH7 : (0 <= index)) (PreH8 : (index <= 32)) (PreH9 : (0 <= point)) (PreH10 : (point < 998244353)) (PreH11 : (0 <= inverse_point)) (PreH12 : (inverse_point < 998244353)) (PreH13 : (0 <= total)) (PreH14 : (total < 998244353)) (PreH15 : (point = (ForwardRootPower (index)))) (PreH16 : (inverse_point = (InverseRootPower (index)))) (PreH17 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH18 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH19 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition valid_sequence_weight_safety_wit_6 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 998244353)) (PreH10 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 998244353)) (PreH13 : (index < 32)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (1 <= limit)) (PreH19 : (limit <= count)) (PreH20 : (0 <= index)) (PreH21 : (index <= 32)) (PreH22 : (0 <= point)) (PreH23 : (point < 998244353)) (PreH24 : (0 <= inverse_point)) (PreH25 : (inverse_point < 998244353)) (PreH26 : (0 <= total)) (PreH27 : (total < 998244353)) (PreH28 : (point = (ForwardRootPower (index)))) (PreH29 : (inverse_point = (InverseRootPower (index)))) (PreH30 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH31 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH32 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "filter" ) )) # Int  |-> retval_2)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> retval_4)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (452798380 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 452798380) ”
.

Definition valid_sequence_weight_safety_wit_7 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_5)) (PreH3 : (retval_5 < 998244353)) (PreH4 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_4)) (PreH6 : (retval_4 < 998244353)) (PreH7 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_3)) (PreH9 : (retval_3 < 998244353)) (PreH10 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH11 : (0 <= retval_2)) (PreH12 : (retval_2 < 998244353)) (PreH13 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH14 : (0 <= retval)) (PreH15 : (retval < 998244353)) (PreH16 : (index < 32)) (PreH17 : (1 <= count)) (PreH18 : (count <= 30)) (PreH19 : (0 <= last_exponent)) (PreH20 : (last_exponent <= 100)) (PreH21 : (1 <= limit)) (PreH22 : (limit <= count)) (PreH23 : (0 <= index)) (PreH24 : (index <= 32)) (PreH25 : (0 <= point)) (PreH26 : (point < 998244353)) (PreH27 : (0 <= inverse_point)) (PreH28 : (inverse_point < 998244353)) (PreH29 : (0 <= total)) (PreH30 : (total < 998244353)) (PreH31 : (point = (ForwardRootPower (index)))) (PreH32 : (inverse_point = (InverseRootPower (index)))) (PreH33 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH34 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH35 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "filter" ) )) # Int  |-> retval_2)
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> retval_5)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> retval_4)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (87557064 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 87557064) ”
.

Definition valid_sequence_weight_safety_wit_8 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> retval_5)
  **  ((( &( "inverse_point" ) )) # Int  |-> retval_6)
  **  ((( &( "total" ) )) # Int  |-> retval_4)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition valid_sequence_weight_safety_wit_9 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> retval_5)
  **  ((( &( "inverse_point" ) )) # Int  |-> retval_6)
  **  ((( &( "total" ) )) # Int  |-> retval_4)
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition valid_sequence_weight_safety_wit_10 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (index >= 32)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (1 <= limit)) (PreH7 : (limit <= count)) (PreH8 : (0 <= index)) (PreH9 : (index <= 32)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= total)) (PreH15 : (total < 998244353)) (PreH16 : (point = (ForwardRootPower (index)))) (PreH17 : (inverse_point = (InverseRootPower (index)))) (PreH18 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH19 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH20 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (967049217 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 967049217) ”
.

Definition valid_sequence_weight_entail_wit_1 :=
(
forall (values: (@list Z)) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (coefficients_2: (@list (@list Z)))  (power_values_2: (@list (@list Z)))  (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 32) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 998244353) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 998244353) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (1 = (ForwardRootPower (0))) ”
  &&  “ (1 = (InverseRootPower (0))) ”
  &&  “ (0 = (RootFilterPrefix (count) (last_exponent) (limit) (values) (0))) ”
  &&  “ (BinomialTablePrefix coefficients_2 (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values_2 values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients_2 )
  **  (IntArray2.full powers 101 31 power_values_2 )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  TT && emp 
|--
  “ (0 = (RootFilterPrefix (count) (last_exponent) (limit) (values) (0))) ”
  &&  “ (1 = (InverseRootPower (0))) ”
  &&  “ (1 = (ForwardRootPower (0))) ”
  &&  emp
).

Definition valid_sequence_weight_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (0 = (RootFilterPrefix (count) (last_exponent) (limit) (values) (0)))
.

Definition valid_sequence_weight_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (1 = (InverseRootPower (0)))
.

Definition valid_sequence_weight_entail_wit_1_split_goal_3 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z)))  (PreH1 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )) (PreH2 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH3 : (1 <= count)) (PreH4 : (count <= 30)) (PreH5 : (0 <= last_exponent)) (PreH6 : (last_exponent <= 100)) (PreH7 : (1 <= limit)) (PreH8 : (limit <= count)) (PreH9 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (1 = (ForwardRootPower (0)))
.

Definition valid_sequence_weight_entail_wit_2 :=
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  EX (coefficients_2: (@list (@list Z)))  (power_values_2: (@list (@list Z)))  (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= 32) ”
  &&  “ (0 <= retval_5) ”
  &&  “ (retval_5 < 998244353) ”
  &&  “ (0 <= retval_6) ”
  &&  “ (retval_6 < 998244353) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (retval_4 < 998244353) ”
  &&  “ (retval_5 = (ForwardRootPower ((index + 1 )))) ”
  &&  “ (retval_6 = (InverseRootPower ((index + 1 )))) ”
  &&  “ (retval_4 = (RootFilterPrefix (count) (last_exponent) (limit) (values) ((index + 1 )))) ”
  &&  “ (BinomialTablePrefix coefficients_2 (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values_2 values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients_2 )
  **  (IntArray2.full powers 101 31 power_values_2 )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  TT && emp 
|--
  “ (((total + ((retval * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) = (RootFilterPrefix (count) (last_exponent) (limit) (values) ((index + 1 )))) ”
  &&  “ (((inverse_point * 87557064 ) % ( 998244353 ) ) = (InverseRootPower ((index + 1 )))) ”
  &&  “ (((point * 452798380 ) % ( 998244353 ) ) = (ForwardRootPower ((index + 1 )))) ”
  &&  emp
).

Definition valid_sequence_weight_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (((total + ((retval * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) = (RootFilterPrefix (count) (last_exponent) (limit) (values) ((index + 1 ))))
.

Definition valid_sequence_weight_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (((inverse_point * 87557064 ) % ( 998244353 ) ) = (InverseRootPower ((index + 1 ))))
.

Definition valid_sequence_weight_entail_wit_2_split_goal_3 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 = ((inverse_point * 87557064 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_6)) (PreH3 : (retval_6 < 998244353)) (PreH4 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_5)) (PreH6 : (retval_5 < 998244353)) (PreH7 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_4)) (PreH9 : (retval_4 < 998244353)) (PreH10 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (retval_3 < 998244353)) (PreH13 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH14 : (0 <= retval_2)) (PreH15 : (retval_2 < 998244353)) (PreH16 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 998244353)) (PreH19 : (index < 32)) (PreH20 : (1 <= count)) (PreH21 : (count <= 30)) (PreH22 : (0 <= last_exponent)) (PreH23 : (last_exponent <= 100)) (PreH24 : (1 <= limit)) (PreH25 : (limit <= count)) (PreH26 : (0 <= index)) (PreH27 : (index <= 32)) (PreH28 : (0 <= point)) (PreH29 : (point < 998244353)) (PreH30 : (0 <= inverse_point)) (PreH31 : (inverse_point < 998244353)) (PreH32 : (0 <= total)) (PreH33 : (total < 998244353)) (PreH34 : (point = (ForwardRootPower (index)))) (PreH35 : (inverse_point = (InverseRootPower (index)))) (PreH36 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH37 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH38 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (((point * 452798380 ) % ( 998244353 ) ) = (ForwardRootPower ((index + 1 ))))
.

Definition valid_sequence_weight_return_wit_1 :=
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z)  (PreH1 : (retval = ((total * 967049217 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (index >= 32)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= last_exponent)) (PreH8 : (last_exponent <= 100)) (PreH9 : (1 <= limit)) (PreH10 : (limit <= count)) (PreH11 : (0 <= index)) (PreH12 : (index <= 32)) (PreH13 : (0 <= point)) (PreH14 : (point < 998244353)) (PreH15 : (0 <= inverse_point)) (PreH16 : (inverse_point < 998244353)) (PreH17 : (0 <= total)) (PreH18 : (total < 998244353)) (PreH19 : (point = (ForwardRootPower (index)))) (PreH20 : (inverse_point = (InverseRootPower (index)))) (PreH21 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH22 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH23 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  EX (coefficients_2: (@list (@list Z)))  (power_values_2: (@list (@list Z)))  (table_2: (@list (@list (@list Z)))) ,
  “ (retval = (ValidSequenceWeight (count) (last_exponent) (limit) (values))) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients_2 )
  **  (IntArray2.full powers 101 31 power_values_2 )
  **  (IntArray3.full evaluations 102 31 31 table_2 )
) \/
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z)  (PreH1 : (retval = ((total * 967049217 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (index >= 32)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= last_exponent)) (PreH8 : (last_exponent <= 100)) (PreH9 : (1 <= limit)) (PreH10 : (limit <= count)) (PreH11 : (0 <= index)) (PreH12 : (index <= 32)) (PreH13 : (0 <= point)) (PreH14 : (point < 998244353)) (PreH15 : (0 <= inverse_point)) (PreH16 : (inverse_point < 998244353)) (PreH17 : (0 <= total)) (PreH18 : (total < 998244353)) (PreH19 : (point = (ForwardRootPower (index)))) (PreH20 : (inverse_point = (InverseRootPower (index)))) (PreH21 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH22 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH23 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  TT && emp 
|--
  “ (((total * 967049217 ) % ( 998244353 ) ) = (ValidSequenceWeight (count) (last_exponent) (limit) (values))) ”
  &&  emp
).

Definition valid_sequence_weight_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z)  (PreH1 : (retval = ((total * 967049217 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (index >= 32)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= last_exponent)) (PreH8 : (last_exponent <= 100)) (PreH9 : (1 <= limit)) (PreH10 : (limit <= count)) (PreH11 : (0 <= index)) (PreH12 : (index <= 32)) (PreH13 : (0 <= point)) (PreH14 : (point < 998244353)) (PreH15 : (0 <= inverse_point)) (PreH16 : (inverse_point < 998244353)) (PreH17 : (0 <= total)) (PreH18 : (total < 998244353)) (PreH19 : (point = (ForwardRootPower (index)))) (PreH20 : (inverse_point = (InverseRootPower (index)))) (PreH21 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH22 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH23 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (((total * 967049217 ) % ( 998244353 ) ) = (ValidSequenceWeight (count) (last_exponent) (limit) (values)))
.

Definition valid_sequence_weight_partial_solve_wit_1 :=
forall (values: (@list Z)) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 30)) (PreH3 : (0 <= last_exponent)) (PreH4 : (last_exponent <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= count)) (PreH7 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Definition valid_sequence_weight_partial_solve_wit_2 :=
forall (values: (@list Z)) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z)))  (PreH1 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (1 <= limit)) (PreH7 : (limit <= count)) (PreH8 : forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353)))),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Definition valid_sequence_weight_partial_solve_wit_3_pure :=
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (index < 32)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (1 <= limit)) (PreH7 : (limit <= count)) (PreH8 : (0 <= index)) (PreH9 : (index <= 32)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= total)) (PreH15 : (total < 998244353)) (PreH16 : (point = (ForwardRootPower (index)))) (PreH17 : (inverse_point = (InverseRootPower (index)))) (PreH18 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH19 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH20 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
) \/
(
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (total <= INT_MAX)) (PreH2 : (inverse_point <= INT_MAX)) (PreH3 : (point <= INT_MAX)) (PreH4 : (index <= INT_MAX)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (last_exponent <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (total >= INT_MIN)) (PreH9 : (inverse_point >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (index >= INT_MIN)) (PreH12 : (limit >= INT_MIN)) (PreH13 : (last_exponent >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (index < 32)) (PreH16 : (1 <= count)) (PreH17 : (count <= 30)) (PreH18 : (0 <= last_exponent)) (PreH19 : (last_exponent <= 100)) (PreH20 : (1 <= limit)) (PreH21 : (limit <= count)) (PreH22 : (0 <= index)) (PreH23 : (index <= 32)) (PreH24 : (0 <= point)) (PreH25 : (point < 998244353)) (PreH26 : (0 <= inverse_point)) (PreH27 : (inverse_point < 998244353)) (PreH28 : (0 <= total)) (PreH29 : (total < 998244353)) (PreH30 : (point = (ForwardRootPower (index)))) (PreH31 : (inverse_point = (InverseRootPower (index)))) (PreH32 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH33 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH34 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
).

Definition valid_sequence_weight_partial_solve_wit_3_pure_split_goal_1 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (total <= INT_MAX)) (PreH2 : (inverse_point <= INT_MAX)) (PreH3 : (point <= INT_MAX)) (PreH4 : (index <= INT_MAX)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (last_exponent <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (total >= INT_MIN)) (PreH9 : (inverse_point >= INT_MIN)) (PreH10 : (point >= INT_MIN)) (PreH11 : (index >= INT_MIN)) (PreH12 : (limit >= INT_MIN)) (PreH13 : (last_exponent >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (index < 32)) (PreH16 : (1 <= count)) (PreH17 : (count <= 30)) (PreH18 : (0 <= last_exponent)) (PreH19 : (last_exponent <= 100)) (PreH20 : (1 <= limit)) (PreH21 : (limit <= count)) (PreH22 : (0 <= index)) (PreH23 : (index <= 32)) (PreH24 : (0 <= point)) (PreH25 : (point < 998244353)) (PreH26 : (0 <= inverse_point)) (PreH27 : (inverse_point < 998244353)) (PreH28 : (0 <= total)) (PreH29 : (total < 998244353)) (PreH30 : (point = (ForwardRootPower (index)))) (PreH31 : (inverse_point = (InverseRootPower (index)))) (PreH32 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH33 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH34 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "last_exponent" ) )) # Int  |-> last_exponent)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "powers" ) )) # Ptr  |-> powers)
  **  ((( &( "evaluations" ) )) # Ptr  |-> evaluations)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "point" ) )) # Int  |-> point)
  **  ((( &( "inverse_point" ) )) # Int  |-> inverse_point)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
.

Definition valid_sequence_weight_partial_solve_wit_3_aux :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (index < 32)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (1 <= limit)) (PreH7 : (limit <= count)) (PreH8 : (0 <= index)) (PreH9 : (index <= 32)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= total)) (PreH15 : (total < 998244353)) (PreH16 : (point = (ForwardRootPower (index)))) (PreH17 : (inverse_point = (InverseRootPower (index)))) (PreH18 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH19 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH20 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  “ (index < 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition valid_sequence_weight_partial_solve_wit_3 := valid_sequence_weight_partial_solve_wit_3_pure -> valid_sequence_weight_partial_solve_wit_3_aux.

Definition valid_sequence_weight_partial_solve_wit_4 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z))))  (PreH1 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (index < 32)) (PreH5 : (1 <= count)) (PreH6 : (count <= 30)) (PreH7 : (0 <= last_exponent)) (PreH8 : (last_exponent <= 100)) (PreH9 : (1 <= limit)) (PreH10 : (limit <= count)) (PreH11 : (0 <= index)) (PreH12 : (index <= 32)) (PreH13 : (0 <= point)) (PreH14 : (point < 998244353)) (PreH15 : (0 <= inverse_point)) (PreH16 : (inverse_point < 998244353)) (PreH17 : (0 <= total)) (PreH18 : (total < 998244353)) (PreH19 : (point = (ForwardRootPower (index)))) (PreH20 : (inverse_point = (InverseRootPower (index)))) (PreH21 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH22 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH23 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (1 <= limit) ”
  &&  “ (limit <= 30) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (index < 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition valid_sequence_weight_partial_solve_wit_5 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z)  (PreH1 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 998244353)) (PreH7 : (index < 32)) (PreH8 : (1 <= count)) (PreH9 : (count <= 30)) (PreH10 : (0 <= last_exponent)) (PreH11 : (last_exponent <= 100)) (PreH12 : (1 <= limit)) (PreH13 : (limit <= count)) (PreH14 : (0 <= index)) (PreH15 : (index <= 32)) (PreH16 : (0 <= point)) (PreH17 : (point < 998244353)) (PreH18 : (0 <= inverse_point)) (PreH19 : (inverse_point < 998244353)) (PreH20 : (0 <= total)) (PreH21 : (total < 998244353)) (PreH22 : (point = (ForwardRootPower (index)))) (PreH23 : (inverse_point = (InverseRootPower (index)))) (PreH24 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH25 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH26 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (index < 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition valid_sequence_weight_partial_solve_wit_6 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 998244353)) (PreH4 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 998244353)) (PreH7 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 998244353)) (PreH10 : (index < 32)) (PreH11 : (1 <= count)) (PreH12 : (count <= 30)) (PreH13 : (0 <= last_exponent)) (PreH14 : (last_exponent <= 100)) (PreH15 : (1 <= limit)) (PreH16 : (limit <= count)) (PreH17 : (0 <= index)) (PreH18 : (index <= 32)) (PreH19 : (0 <= point)) (PreH20 : (point < 998244353)) (PreH21 : (0 <= inverse_point)) (PreH22 : (inverse_point < 998244353)) (PreH23 : (0 <= total)) (PreH24 : (total < 998244353)) (PreH25 : (point = (ForwardRootPower (index)))) (PreH26 : (inverse_point = (InverseRootPower (index)))) (PreH27 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH28 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH29 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ (retval_3 = ((retval * retval_2 ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (index < 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition valid_sequence_weight_partial_solve_wit_7 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 998244353)) (PreH4 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 998244353)) (PreH7 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 998244353)) (PreH10 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 998244353)) (PreH13 : (index < 32)) (PreH14 : (1 <= count)) (PreH15 : (count <= 30)) (PreH16 : (0 <= last_exponent)) (PreH17 : (last_exponent <= 100)) (PreH18 : (1 <= limit)) (PreH19 : (limit <= count)) (PreH20 : (0 <= index)) (PreH21 : (index <= 32)) (PreH22 : (0 <= point)) (PreH23 : (point < 998244353)) (PreH24 : (0 <= inverse_point)) (PreH25 : (inverse_point < 998244353)) (PreH26 : (0 <= total)) (PreH27 : (total < 998244353)) (PreH28 : (point = (ForwardRootPower (index)))) (PreH29 : (inverse_point = (InverseRootPower (index)))) (PreH30 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH31 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH32 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= 452798380) ”
  &&  “ (452798380 < 998244353) ”
  &&  “ (retval_4 = ((total + retval_3 ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (retval_4 < 998244353) ”
  &&  “ (retval_3 = ((retval * retval_2 ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (index < 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition valid_sequence_weight_partial_solve_wit_8 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (index: Z) (point: Z) (inverse_point: Z) (total: Z) (retval: Z) (table: (@list (@list (@list Z)))) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 = ((point * 452798380 ) % ( 998244353 ) ))) (PreH2 : (0 <= retval_5)) (PreH3 : (retval_5 < 998244353)) (PreH4 : (retval_4 = ((total + retval_3 ) % ( 998244353 ) ))) (PreH5 : (0 <= retval_4)) (PreH6 : (retval_4 < 998244353)) (PreH7 : (retval_3 = ((retval * retval_2 ) % ( 998244353 ) ))) (PreH8 : (0 <= retval_3)) (PreH9 : (retval_3 < 998244353)) (PreH10 : (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point)))) (PreH11 : (0 <= retval_2)) (PreH12 : (retval_2 < 998244353)) (PreH13 : (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0)))) (PreH14 : (0 <= retval)) (PreH15 : (retval < 998244353)) (PreH16 : (index < 32)) (PreH17 : (1 <= count)) (PreH18 : (count <= 30)) (PreH19 : (0 <= last_exponent)) (PreH20 : (last_exponent <= 100)) (PreH21 : (1 <= limit)) (PreH22 : (limit <= count)) (PreH23 : (0 <= index)) (PreH24 : (index <= 32)) (PreH25 : (0 <= point)) (PreH26 : (point < 998244353)) (PreH27 : (0 <= inverse_point)) (PreH28 : (inverse_point < 998244353)) (PreH29 : (0 <= total)) (PreH30 : (total < 998244353)) (PreH31 : (point = (ForwardRootPower (index)))) (PreH32 : (inverse_point = (InverseRootPower (index)))) (PreH33 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH34 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH35 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
|--
  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= 87557064) ”
  &&  “ (87557064 < 998244353) ”
  &&  “ (retval_5 = ((point * 452798380 ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_5) ”
  &&  “ (retval_5 < 998244353) ”
  &&  “ (retval_4 = ((total + retval_3 ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (retval_4 < 998244353) ”
  &&  “ (retval_3 = ((retval * retval_2 ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 998244353) ”
  &&  “ (retval_2 = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 998244353) ”
  &&  “ (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (index < 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
  **  (IntArray.full weights (last_exponent + 1 ) values )
.

Definition valid_sequence_weight_partial_solve_wit_9 :=
forall (values: (@list Z)) (count: Z) (last_exponent: Z) (limit: Z) (weights: Z) (choose: Z) (powers: Z) (evaluations: Z) (coefficients: (@list (@list Z))) (power_values: (@list (@list Z))) (table: (@list (@list (@list Z)))) (index: Z) (point: Z) (inverse_point: Z) (total: Z)  (PreH1 : (index >= 32)) (PreH2 : (1 <= count)) (PreH3 : (count <= 30)) (PreH4 : (0 <= last_exponent)) (PreH5 : (last_exponent <= 100)) (PreH6 : (1 <= limit)) (PreH7 : (limit <= count)) (PreH8 : (0 <= index)) (PreH9 : (index <= 32)) (PreH10 : (0 <= point)) (PreH11 : (point < 998244353)) (PreH12 : (0 <= inverse_point)) (PreH13 : (inverse_point < 998244353)) (PreH14 : (0 <= total)) (PreH15 : (total < 998244353)) (PreH16 : (point = (ForwardRootPower (index)))) (PreH17 : (inverse_point = (InverseRootPower (index)))) (PreH18 : (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index)))) (PreH19 : (BinomialTablePrefix coefficients (count + 1 ) 0 )) (PreH20 : (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 )),
  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
|--
  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (0 <= 967049217) ”
  &&  “ (967049217 < 998244353) ”
  &&  “ (index >= 32) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= 32) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  “ (0 <= total) ”
  &&  “ (total < 998244353) ”
  &&  “ (point = (ForwardRootPower (index))) ”
  &&  “ (inverse_point = (InverseRootPower (index))) ”
  &&  “ (total = (RootFilterPrefix (count) (last_exponent) (limit) (values) (index))) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTablePrefix power_values values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )
.

Module Type VC_Correct.

Include array3_Strategy_Correct.
Include array2_Strategy_Correct.

Axiom proof_of_modular_product_safety_wit_1 : modular_product_safety_wit_1.
Axiom proof_of_modular_product_safety_wit_2 : modular_product_safety_wit_2.
Axiom proof_of_modular_product_safety_wit_3 : modular_product_safety_wit_3.
Axiom proof_of_modular_product_return_wit_1 : modular_product_return_wit_1.
Axiom proof_of_modular_sum_safety_wit_1 : modular_sum_safety_wit_1.
Axiom proof_of_modular_sum_safety_wit_2 : modular_sum_safety_wit_2.
Axiom proof_of_modular_sum_safety_wit_3 : modular_sum_safety_wit_3.
Axiom proof_of_modular_sum_safety_wit_4 : modular_sum_safety_wit_4.
Axiom proof_of_modular_sum_return_wit_1 : modular_sum_return_wit_1.
Axiom proof_of_modular_sum_return_wit_2 : modular_sum_return_wit_2.
Axiom proof_of_build_binomial_table_safety_wit_1 : build_binomial_table_safety_wit_1.
Axiom proof_of_build_binomial_table_safety_wit_2 : build_binomial_table_safety_wit_2.
Axiom proof_of_build_binomial_table_safety_wit_3 : build_binomial_table_safety_wit_3.
Axiom proof_of_build_binomial_table_safety_wit_4 : build_binomial_table_safety_wit_4.
Axiom proof_of_build_binomial_table_safety_wit_5 : build_binomial_table_safety_wit_5.
Axiom proof_of_build_binomial_table_safety_wit_6 : build_binomial_table_safety_wit_6.
Axiom proof_of_build_binomial_table_safety_wit_7 : build_binomial_table_safety_wit_7.
Axiom proof_of_build_binomial_table_safety_wit_8 : build_binomial_table_safety_wit_8.
Axiom proof_of_build_binomial_table_safety_wit_9 : build_binomial_table_safety_wit_9.
Axiom proof_of_build_binomial_table_safety_wit_10 : build_binomial_table_safety_wit_10.
Axiom proof_of_build_binomial_table_safety_wit_11 : build_binomial_table_safety_wit_11.
Axiom proof_of_build_binomial_table_safety_wit_12 : build_binomial_table_safety_wit_12.
Axiom proof_of_build_binomial_table_safety_wit_13 : build_binomial_table_safety_wit_13.
Axiom proof_of_build_binomial_table_safety_wit_14 : build_binomial_table_safety_wit_14.
Axiom proof_of_build_binomial_table_safety_wit_15 : build_binomial_table_safety_wit_15.
Axiom proof_of_build_binomial_table_entail_wit_1 : build_binomial_table_entail_wit_1.
Axiom proof_of_build_binomial_table_entail_wit_2 : build_binomial_table_entail_wit_2.
Axiom proof_of_build_binomial_table_entail_wit_3 : build_binomial_table_entail_wit_3.
Axiom proof_of_build_binomial_table_entail_wit_4 : build_binomial_table_entail_wit_4.
Axiom proof_of_build_binomial_table_return_wit_1 : build_binomial_table_return_wit_1.
Axiom proof_of_build_binomial_table_partial_solve_wit_1 : build_binomial_table_partial_solve_wit_1.
Axiom proof_of_build_binomial_table_partial_solve_wit_2 : build_binomial_table_partial_solve_wit_2.
Axiom proof_of_build_binomial_table_partial_solve_wit_3 : build_binomial_table_partial_solve_wit_3.
Axiom proof_of_build_binomial_table_partial_solve_wit_4_pure : build_binomial_table_partial_solve_wit_4_pure.
Axiom proof_of_build_binomial_table_partial_solve_wit_4 : build_binomial_table_partial_solve_wit_4.
Axiom proof_of_build_binomial_table_partial_solve_wit_5 : build_binomial_table_partial_solve_wit_5.
Axiom proof_of_build_binomial_table_partial_solve_wit_6 : build_binomial_table_partial_solve_wit_6.
Axiom proof_of_build_weight_powers_safety_wit_1 : build_weight_powers_safety_wit_1.
Axiom proof_of_build_weight_powers_safety_wit_2 : build_weight_powers_safety_wit_2.
Axiom proof_of_build_weight_powers_safety_wit_3 : build_weight_powers_safety_wit_3.
Axiom proof_of_build_weight_powers_safety_wit_4 : build_weight_powers_safety_wit_4.
Axiom proof_of_build_weight_powers_safety_wit_5 : build_weight_powers_safety_wit_5.
Axiom proof_of_build_weight_powers_safety_wit_6 : build_weight_powers_safety_wit_6.
Axiom proof_of_build_weight_powers_safety_wit_7 : build_weight_powers_safety_wit_7.
Axiom proof_of_build_weight_powers_safety_wit_8 : build_weight_powers_safety_wit_8.
Axiom proof_of_build_weight_powers_safety_wit_9 : build_weight_powers_safety_wit_9.
Axiom proof_of_build_weight_powers_safety_wit_10 : build_weight_powers_safety_wit_10.
Axiom proof_of_build_weight_powers_entail_wit_1 : build_weight_powers_entail_wit_1.
Axiom proof_of_build_weight_powers_entail_wit_2 : build_weight_powers_entail_wit_2.
Axiom proof_of_build_weight_powers_entail_wit_3 : build_weight_powers_entail_wit_3.
Axiom proof_of_build_weight_powers_entail_wit_4 : build_weight_powers_entail_wit_4.
Axiom proof_of_build_weight_powers_return_wit_1 : build_weight_powers_return_wit_1.
Axiom proof_of_build_weight_powers_partial_solve_wit_1 : build_weight_powers_partial_solve_wit_1.
Axiom proof_of_build_weight_powers_partial_solve_wit_2 : build_weight_powers_partial_solve_wit_2.
Axiom proof_of_build_weight_powers_partial_solve_wit_3 : build_weight_powers_partial_solve_wit_3.
Axiom proof_of_build_weight_powers_partial_solve_wit_4_pure : build_weight_powers_partial_solve_wit_4_pure.
Axiom proof_of_build_weight_powers_partial_solve_wit_4 : build_weight_powers_partial_solve_wit_4.
Axiom proof_of_build_weight_powers_partial_solve_wit_5 : build_weight_powers_partial_solve_wit_5.
Axiom proof_of_evaluate_carry_bits_safety_wit_1 : evaluate_carry_bits_safety_wit_1.
Axiom proof_of_evaluate_carry_bits_safety_wit_2 : evaluate_carry_bits_safety_wit_2.
Axiom proof_of_evaluate_carry_bits_safety_wit_3 : evaluate_carry_bits_safety_wit_3.
Axiom proof_of_evaluate_carry_bits_safety_wit_4 : evaluate_carry_bits_safety_wit_4.
Axiom proof_of_evaluate_carry_bits_safety_wit_5 : evaluate_carry_bits_safety_wit_5.
Axiom proof_of_evaluate_carry_bits_safety_wit_6 : evaluate_carry_bits_safety_wit_6.
Axiom proof_of_evaluate_carry_bits_safety_wit_7 : evaluate_carry_bits_safety_wit_7.
Axiom proof_of_evaluate_carry_bits_safety_wit_8 : evaluate_carry_bits_safety_wit_8.
Axiom proof_of_evaluate_carry_bits_safety_wit_9 : evaluate_carry_bits_safety_wit_9.
Axiom proof_of_evaluate_carry_bits_entail_wit_1 : evaluate_carry_bits_entail_wit_1.
Axiom proof_of_evaluate_carry_bits_entail_wit_2_1 : evaluate_carry_bits_entail_wit_2_1.
Axiom proof_of_evaluate_carry_bits_entail_wit_2_2 : evaluate_carry_bits_entail_wit_2_2.
Axiom proof_of_evaluate_carry_bits_return_wit_1 : evaluate_carry_bits_return_wit_1.
Axiom proof_of_evaluate_carry_bits_partial_solve_wit_1 : evaluate_carry_bits_partial_solve_wit_1.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_1 : evaluate_sequence_polynomial_safety_wit_1.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_2 : evaluate_sequence_polynomial_safety_wit_2.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_3 : evaluate_sequence_polynomial_safety_wit_3.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_4 : evaluate_sequence_polynomial_safety_wit_4.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_5 : evaluate_sequence_polynomial_safety_wit_5.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_6 : evaluate_sequence_polynomial_safety_wit_6.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_7 : evaluate_sequence_polynomial_safety_wit_7.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_8 : evaluate_sequence_polynomial_safety_wit_8.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_9 : evaluate_sequence_polynomial_safety_wit_9.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_10 : evaluate_sequence_polynomial_safety_wit_10.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_11 : evaluate_sequence_polynomial_safety_wit_11.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_12 : evaluate_sequence_polynomial_safety_wit_12.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_13 : evaluate_sequence_polynomial_safety_wit_13.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_14 : evaluate_sequence_polynomial_safety_wit_14.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_15 : evaluate_sequence_polynomial_safety_wit_15.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_16 : evaluate_sequence_polynomial_safety_wit_16.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_17 : evaluate_sequence_polynomial_safety_wit_17.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_18 : evaluate_sequence_polynomial_safety_wit_18.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_19 : evaluate_sequence_polynomial_safety_wit_19.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_20 : evaluate_sequence_polynomial_safety_wit_20.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_21 : evaluate_sequence_polynomial_safety_wit_21.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_22 : evaluate_sequence_polynomial_safety_wit_22.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_23 : evaluate_sequence_polynomial_safety_wit_23.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_24 : evaluate_sequence_polynomial_safety_wit_24.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_25 : evaluate_sequence_polynomial_safety_wit_25.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_26 : evaluate_sequence_polynomial_safety_wit_26.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_27 : evaluate_sequence_polynomial_safety_wit_27.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_28 : evaluate_sequence_polynomial_safety_wit_28.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_29 : evaluate_sequence_polynomial_safety_wit_29.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_30 : evaluate_sequence_polynomial_safety_wit_30.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_31 : evaluate_sequence_polynomial_safety_wit_31.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_32 : evaluate_sequence_polynomial_safety_wit_32.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_33 : evaluate_sequence_polynomial_safety_wit_33.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_34 : evaluate_sequence_polynomial_safety_wit_34.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_35 : evaluate_sequence_polynomial_safety_wit_35.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_36 : evaluate_sequence_polynomial_safety_wit_36.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_37 : evaluate_sequence_polynomial_safety_wit_37.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_38 : evaluate_sequence_polynomial_safety_wit_38.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_39 : evaluate_sequence_polynomial_safety_wit_39.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_40 : evaluate_sequence_polynomial_safety_wit_40.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_41 : evaluate_sequence_polynomial_safety_wit_41.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_42 : evaluate_sequence_polynomial_safety_wit_42.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_43 : evaluate_sequence_polynomial_safety_wit_43.
Axiom proof_of_evaluate_sequence_polynomial_safety_wit_44 : evaluate_sequence_polynomial_safety_wit_44.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_1 : evaluate_sequence_polynomial_entail_wit_1.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_2 : evaluate_sequence_polynomial_entail_wit_2.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_3_1 : evaluate_sequence_polynomial_entail_wit_3_1.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_3_2 : evaluate_sequence_polynomial_entail_wit_3_2.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_4 : evaluate_sequence_polynomial_entail_wit_4.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_5 : evaluate_sequence_polynomial_entail_wit_5.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_6 : evaluate_sequence_polynomial_entail_wit_6.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_7 : evaluate_sequence_polynomial_entail_wit_7.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_8 : evaluate_sequence_polynomial_entail_wit_8.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_9 : evaluate_sequence_polynomial_entail_wit_9.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_10_1 : evaluate_sequence_polynomial_entail_wit_10_1.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_10_2 : evaluate_sequence_polynomial_entail_wit_10_2.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_11 : evaluate_sequence_polynomial_entail_wit_11.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_12 : evaluate_sequence_polynomial_entail_wit_12.
Axiom proof_of_evaluate_sequence_polynomial_entail_wit_13 : evaluate_sequence_polynomial_entail_wit_13.
Axiom proof_of_evaluate_sequence_polynomial_return_wit_1 : evaluate_sequence_polynomial_return_wit_1.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_1_pure : evaluate_sequence_polynomial_partial_solve_wit_1_pure.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_1 : evaluate_sequence_polynomial_partial_solve_wit_1.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_2 : evaluate_sequence_polynomial_partial_solve_wit_2.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_3 : evaluate_sequence_polynomial_partial_solve_wit_3.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_4 : evaluate_sequence_polynomial_partial_solve_wit_4.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_5 : evaluate_sequence_polynomial_partial_solve_wit_5.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure : evaluate_sequence_polynomial_partial_solve_wit_6_pure.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_6 : evaluate_sequence_polynomial_partial_solve_wit_6.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_7 : evaluate_sequence_polynomial_partial_solve_wit_7.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_8_pure : evaluate_sequence_polynomial_partial_solve_wit_8_pure.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_8 : evaluate_sequence_polynomial_partial_solve_wit_8.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_9 : evaluate_sequence_polynomial_partial_solve_wit_9.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_10 : evaluate_sequence_polynomial_partial_solve_wit_10.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_11 : evaluate_sequence_polynomial_partial_solve_wit_11.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_12 : evaluate_sequence_polynomial_partial_solve_wit_12.
Axiom proof_of_evaluate_sequence_polynomial_partial_solve_wit_13 : evaluate_sequence_polynomial_partial_solve_wit_13.
Axiom proof_of_evaluate_degree_filter_safety_wit_1 : evaluate_degree_filter_safety_wit_1.
Axiom proof_of_evaluate_degree_filter_safety_wit_2 : evaluate_degree_filter_safety_wit_2.
Axiom proof_of_evaluate_degree_filter_safety_wit_3 : evaluate_degree_filter_safety_wit_3.
Axiom proof_of_evaluate_degree_filter_safety_wit_4 : evaluate_degree_filter_safety_wit_4.
Axiom proof_of_evaluate_degree_filter_safety_wit_5 : evaluate_degree_filter_safety_wit_5.
Axiom proof_of_evaluate_degree_filter_entail_wit_1 : evaluate_degree_filter_entail_wit_1.
Axiom proof_of_evaluate_degree_filter_entail_wit_2 : evaluate_degree_filter_entail_wit_2.
Axiom proof_of_evaluate_degree_filter_return_wit_1 : evaluate_degree_filter_return_wit_1.
Axiom proof_of_evaluate_degree_filter_partial_solve_wit_1 : evaluate_degree_filter_partial_solve_wit_1.
Axiom proof_of_evaluate_degree_filter_partial_solve_wit_2 : evaluate_degree_filter_partial_solve_wit_2.
Axiom proof_of_valid_sequence_weight_safety_wit_1 : valid_sequence_weight_safety_wit_1.
Axiom proof_of_valid_sequence_weight_safety_wit_2 : valid_sequence_weight_safety_wit_2.
Axiom proof_of_valid_sequence_weight_safety_wit_3 : valid_sequence_weight_safety_wit_3.
Axiom proof_of_valid_sequence_weight_safety_wit_4 : valid_sequence_weight_safety_wit_4.
Axiom proof_of_valid_sequence_weight_safety_wit_5 : valid_sequence_weight_safety_wit_5.
Axiom proof_of_valid_sequence_weight_safety_wit_6 : valid_sequence_weight_safety_wit_6.
Axiom proof_of_valid_sequence_weight_safety_wit_7 : valid_sequence_weight_safety_wit_7.
Axiom proof_of_valid_sequence_weight_safety_wit_8 : valid_sequence_weight_safety_wit_8.
Axiom proof_of_valid_sequence_weight_safety_wit_9 : valid_sequence_weight_safety_wit_9.
Axiom proof_of_valid_sequence_weight_safety_wit_10 : valid_sequence_weight_safety_wit_10.
Axiom proof_of_valid_sequence_weight_entail_wit_1 : valid_sequence_weight_entail_wit_1.
Axiom proof_of_valid_sequence_weight_entail_wit_2 : valid_sequence_weight_entail_wit_2.
Axiom proof_of_valid_sequence_weight_return_wit_1 : valid_sequence_weight_return_wit_1.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_1 : valid_sequence_weight_partial_solve_wit_1.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_2 : valid_sequence_weight_partial_solve_wit_2.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_3_pure : valid_sequence_weight_partial_solve_wit_3_pure.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_3 : valid_sequence_weight_partial_solve_wit_3.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_4 : valid_sequence_weight_partial_solve_wit_4.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_5 : valid_sequence_weight_partial_solve_wit_5.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_6 : valid_sequence_weight_partial_solve_wit_6.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_7 : valid_sequence_weight_partial_solve_wit_7.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_8 : valid_sequence_weight_partial_solve_wit_8.
Axiom proof_of_valid_sequence_weight_partial_solve_wit_9 : valid_sequence_weight_partial_solve_wit_9.

End VC_Correct.
