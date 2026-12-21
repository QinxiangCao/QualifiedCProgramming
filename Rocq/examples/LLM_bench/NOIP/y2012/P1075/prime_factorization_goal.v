From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1075 Require Import prime_factorization_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1075 Require Import prime_factorization_c_program_spec.
Import prime_factorization_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1075.prime_factorization_lib.
Local Open Scope sac_scope.

(*----- Function largest_prime_factor -----*)

Definition largest_prime_factor_safety_wit_1 :=
forall (n: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (prime p )) (PreH4 : (prime q )) (PreH5 : (p < q)) (PreH6 : (n = (p * q ))),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition largest_prime_factor_safety_wit_2 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (2 <= d)) (PreH4 : (d <= n)) (PreH5 : (prime p )) (PreH6 : (prime q )) (PreH7 : (p < q)) (PreH8 : (n = (p * q ))) (PreH9 : (d <= p)) (PreH10 : ~((HasFactorBetween n 2 d ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((n <> (INT_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition largest_prime_factor_safety_wit_3 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (2 <= d)) (PreH4 : (d <= n)) (PreH5 : (prime p )) (PreH6 : (prime q )) (PreH7 : (p < q)) (PreH8 : (n = (p * q ))) (PreH9 : (d <= p)) (PreH10 : ~((HasFactorBetween n 2 d ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition largest_prime_factor_safety_wit_4 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition largest_prime_factor_safety_wit_5 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition largest_prime_factor_safety_wit_6 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((n <> (INT_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition largest_prime_factor_entail_wit_1 :=
(
forall (n: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (prime p )) (PreH4 : (prime q )) (PreH5 : (p < q)) (PreH6 : (n = (p * q ))),
  TT && emp 
|--
  EX (p_2: Z)  (q_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 2000000000) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= n) ”
  &&  “ (prime p_2 ) ”
  &&  “ (prime q_2 ) ”
  &&  “ (p_2 < q_2) ”
  &&  “ (n = (p_2 * q_2 )) ”
  &&  “ (2 <= p_2) ”
  &&  “ ~((HasFactorBetween n 2 2 )) ”
  &&  emp
) \/
(
forall (n: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (prime p )) (PreH4 : (prime q )) (PreH5 : (p < q)) (PreH6 : (n = (p * q ))),
  TT && emp 
|--
  “ ~((HasFactorBetween (p * q ) 2 2 )) ”
  &&  “ (2 <= p) ”
  &&  “ (2 <= (p * q )) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_1_split_goal_1 :=
forall (n: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (prime p )) (PreH4 : (prime q )) (PreH5 : (p < q)) (PreH6 : (n = (p * q ))),
  ~((HasFactorBetween (p * q ) 2 2 ))
.

Definition largest_prime_factor_entail_wit_1_split_goal_2 :=
forall (n: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (prime p )) (PreH4 : (prime q )) (PreH5 : (p < q)) (PreH6 : (n = (p * q ))),
  (2 <= p)
.

Definition largest_prime_factor_entail_wit_1_split_goal_3 :=
forall (n: Z) (p: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)) (PreH3 : (prime p )) (PreH4 : (prime q )) (PreH5 : (p < q)) (PreH6 : (n = (p * q ))),
  (2 <= (p * q ))
.

Definition largest_prime_factor_entail_wit_2 :=
(
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  TT && emp 
|--
  EX (p_2: Z)  (q_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 2000000000) ”
  &&  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= n) ”
  &&  “ (prime p_2 ) ”
  &&  “ (prime q_2 ) ”
  &&  “ (p_2 < q_2) ”
  &&  “ (n = (p_2 * q_2 )) ”
  &&  “ ((d + 1 ) <= p_2) ”
  &&  “ ~((HasFactorBetween n 2 (d + 1 ) )) ”
  &&  emp
) \/
(
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  TT && emp 
|--
  “ ~((HasFactorBetween (p * q ) 2 (d + 1 ) )) ”
  &&  “ ((d + 1 ) <= p) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_2_split_goal_1 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  ~((HasFactorBetween (p * q ) 2 (d + 1 ) ))
.

Definition largest_prime_factor_entail_wit_2_split_goal_2 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  ((d + 1 ) <= p)
.

Definition largest_prime_factor_return_wit_1 :=
(
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  TT && emp 
|--
  “ (LargerPrimeFactor n (n ÷ d ) ) ”
  &&  emp
) \/
(
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  TT && emp 
|--
  “ (LargerPrimeFactor (p * q ) ((p * q ) ÷ d ) ) ”
  &&  emp
).

Definition largest_prime_factor_return_wit_1_split_goal_1 :=
forall (n: Z) (d: Z) (p: Z) (q: Z)  (PreH1 : ((n % ( d ) ) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000000)) (PreH4 : (2 <= d)) (PreH5 : (d <= n)) (PreH6 : (prime p )) (PreH7 : (prime q )) (PreH8 : (p < q)) (PreH9 : (n = (p * q ))) (PreH10 : (d <= p)) (PreH11 : ~((HasFactorBetween n 2 d ))),
  (LargerPrimeFactor (p * q ) ((p * q ) ÷ d ) )
.

Module Type VC_Correct.


Axiom proof_of_largest_prime_factor_safety_wit_1 : largest_prime_factor_safety_wit_1.
Axiom proof_of_largest_prime_factor_safety_wit_2 : largest_prime_factor_safety_wit_2.
Axiom proof_of_largest_prime_factor_safety_wit_3 : largest_prime_factor_safety_wit_3.
Axiom proof_of_largest_prime_factor_safety_wit_4 : largest_prime_factor_safety_wit_4.
Axiom proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Axiom proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Axiom proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Axiom proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Axiom proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.

End VC_Correct.
