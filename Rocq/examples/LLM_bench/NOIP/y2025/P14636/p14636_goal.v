From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_c_program_spec.
Import p14636_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14636.p14636_lib.
Local Open Scope sac_scope.

(*----- Function sale_power -----*)

Definition sale_power_safety_wit_1 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_power_safety_wit_2 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < 998244353)) (PreH3 : (0 <= exponent)) (PreH4 : (exponent <= 998244351)) (PreH5 : (0 <= result)) (PreH6 : (result < 998244353)) (PreH7 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_power_safety_wit_3 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (exponent > 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 998244353)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 998244351)) (PreH6 : (0 <= result)) (PreH7 : (result < 998244353)) (PreH8 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((exponent <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sale_power_safety_wit_4 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (exponent > 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 998244353)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 998244351)) (PreH6 : (0 <= result)) (PreH7 : (result < 998244353)) (PreH8 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sale_power_safety_wit_5 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (exponent > 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 998244353)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 998244351)) (PreH6 : (0 <= result)) (PreH7 : (result < 998244353)) (PreH8 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_power_safety_wit_6 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((result * base ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_power_safety_wit_7 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((result * base ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (result * base )) ”
.

Definition sale_power_safety_wit_8 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_power_safety_wit_9 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)))
|--
  “ (((base * base ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_power_safety_wit_10 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)))
|--
  “ ((base * base ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base * base )) ”
.

Definition sale_power_safety_wit_11 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)))
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_power_safety_wit_12 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((base * base ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_power_safety_wit_13 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((base * base ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base * base )) ”
.

Definition sale_power_safety_wit_14 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_power_safety_wit_15 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)))
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)))
|--
  “ ((exponent <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sale_power_safety_wit_16 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)))
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sale_power_safety_wit_17 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)))
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((exponent <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sale_power_safety_wit_18 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((( &( "base" ) )) # Int  |-> (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)))
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sale_power_entail_wit_1 :=
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)),
  TT && emp 
|--
  “ (0 <= base) ”
  &&  “ (base < 998244353) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 998244351) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 998244353) ”
  &&  “ (((1 * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e))) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)),
  TT && emp 
|--
  “ (((1 * (sale_modpow (b) (e)) ) % ( 998244353 ) ) = (sale_modpow (b) (e))) ”
  &&  emp
).

Definition sale_power_entail_wit_1_split_goal_1 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)),
  (((1 * (sale_modpow (b) (e)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))
.

Definition sale_power_entail_wit_2_1 :=
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  TT && emp 
|--
  “ (0 <= (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ”
  &&  “ ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ (0 <= (exponent ÷ 2 )) ”
  &&  “ ((exponent ÷ 2 ) <= 998244351) ”
  &&  “ (0 <= (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32))) ”
  &&  “ ((signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ ((((signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)) * (sale_modpow ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ((exponent ÷ 2 ))) ) % ( 998244353 ) ) = (sale_modpow (b) (e))) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  TT && emp 
|--
  “ ((((signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)) * (sale_modpow ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ((exponent ÷ 2 ))) ) % ( 998244353 ) ) = (sale_modpow (b) (e))) ”
  &&  “ ((signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ (0 <= (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32))) ”
  &&  “ ((exponent ÷ 2 ) <= 998244351) ”
  &&  “ (0 <= (exponent ÷ 2 )) ”
  &&  “ ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ (0 <= (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ”
  &&  emp
).

Definition sale_power_entail_wit_2_1_split_goal_1 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((((signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)) * (sale_modpow ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ((exponent ÷ 2 ))) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))
.

Definition sale_power_entail_wit_2_1_split_goal_2 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)) < 998244353)
.

Definition sale_power_entail_wit_2_1_split_goal_3 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (0 <= (signed_last_nbits (((result * base ) % ( 998244353 ) )) (32)))
.

Definition sale_power_entail_wit_2_1_split_goal_4 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((exponent ÷ 2 ) <= 998244351)
.

Definition sale_power_entail_wit_2_1_split_goal_5 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (0 <= (exponent ÷ 2 ))
.

Definition sale_power_entail_wit_2_1_split_goal_6 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)) < 998244353)
.

Definition sale_power_entail_wit_2_1_split_goal_7 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) = 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (0 <= (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)))
.

Definition sale_power_entail_wit_2_2 :=
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  TT && emp 
|--
  “ (0 <= (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ”
  &&  “ ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ (0 <= (exponent ÷ 2 )) ”
  &&  “ ((exponent ÷ 2 ) <= 998244351) ”
  &&  “ (0 <= result) ”
  &&  “ (result < 998244353) ”
  &&  “ (((result * (sale_modpow ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ((exponent ÷ 2 ))) ) % ( 998244353 ) ) = (sale_modpow (b) (e))) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  TT && emp 
|--
  “ (((result * (sale_modpow ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ((exponent ÷ 2 ))) ) % ( 998244353 ) ) = (sale_modpow (b) (e))) ”
  &&  “ ((exponent ÷ 2 ) <= 998244351) ”
  &&  “ (0 <= (exponent ÷ 2 )) ”
  &&  “ ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)) < 998244353) ”
  &&  “ (0 <= (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ”
  &&  emp
).

Definition sale_power_entail_wit_2_2_split_goal_1 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (((result * (sale_modpow ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32))) ((exponent ÷ 2 ))) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))
.

Definition sale_power_entail_wit_2_2_split_goal_2 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((exponent ÷ 2 ) <= 998244351)
.

Definition sale_power_entail_wit_2_2_split_goal_3 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (0 <= (exponent ÷ 2 ))
.

Definition sale_power_entail_wit_2_2_split_goal_4 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  ((signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)) < 998244353)
.

Definition sale_power_entail_wit_2_2_split_goal_5 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : ((exponent % ( 2 ) ) <> 1)) (PreH2 : (exponent > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 998244353)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 998244351)) (PreH7 : (0 <= result)) (PreH8 : (result < 998244353)) (PreH9 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (0 <= (signed_last_nbits (((base * base ) % ( 998244353 ) )) (32)))
.

Definition sale_power_return_wit_1 :=
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (exponent <= 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 998244353)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 998244351)) (PreH6 : (0 <= result)) (PreH7 : (result < 998244353)) (PreH8 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  TT && emp 
|--
  “ (result = (sale_modpow (b) (e))) ”
  &&  “ (0 <= result) ”
  &&  “ (result < 998244353) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (exponent <= 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 998244353)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 998244351)) (PreH6 : (0 <= result)) (PreH7 : (result < 998244353)) (PreH8 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  TT && emp 
|--
  “ (result = (sale_modpow (b) (e))) ”
  &&  emp
).

Definition sale_power_return_wit_1_split_goal_1 :=
forall (b: Z) (e: Z) (base: Z) (exponent: Z) (result: Z)  (PreH1 : (exponent <= 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 998244353)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 998244351)) (PreH6 : (0 <= result)) (PreH7 : (result < 998244353)) (PreH8 : (((result * (sale_modpow (base) (exponent)) ) % ( 998244353 ) ) = (sale_modpow (b) (e)))),
  (result = (sale_modpow (b) (e)))
.

(*----- Function sale_count -----*)

Definition sale_count_safety_wit_1 :=
forall (original: (@list Z)) (oldfac: (@list Z)) (oldinv: (@list Z)) (oldpower: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z)  (PreH1 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))),
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n original )
  **  (IntArray.full fac (n + 1 ) oldfac )
  **  (IntArray.full invfac (n + 1 ) oldinv )
  **  (IntArray.full power (n + 1 ) oldpower )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition sale_count_safety_wit_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) > (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "pick" ) )) # Int  |-> q)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition sale_count_safety_wit_5 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) > (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "pick" ) )) # Int  |-> q)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_6 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) <= (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "pick" ) )) # Int  |-> pick)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition sale_count_safety_wit_7 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) <= (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "pick" ) )) # Int  |-> pick)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_8 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n ((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth s values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "pick" ) )) # Int  |-> pick)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition sale_count_safety_wit_9 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n ((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth s values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "pick" ) )) # Int  |-> pick)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_10 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_11 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_12 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (0) (1) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_13 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (0) (1) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_14 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full power (n + 1 ) ((@replace_Znth Z) (0) (1) (ps)) )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (0) (1) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_15 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((((Znth (t - 1 ) fs 0) * t ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_16 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (t - 1 ) fs 0) * t ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (t - 1 ) fs 0) * t )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (t - 1 ) fs 0) * t ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (t - 1 ) fs 0) * t )) ”
).

Definition sale_count_safety_wit_16_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (t - 1 ) fs 0) * t ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_16_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT64_MIN) <= ((Znth (t - 1 ) fs 0) * t )) ”
.

Definition sale_count_safety_wit_17 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((t - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t - 1 )) ”
.

Definition sale_count_safety_wit_18 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_19 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_20 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((((Znth (t - 1 ) ps 0) * 2 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_21 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((Znth (t - 1 ) ps 0) * 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (t - 1 ) ps 0) * 2 )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((Znth (t - 1 ) ps 0) * 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (t - 1 ) ps 0) * 2 )) ”
).

Definition sale_count_safety_wit_21_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((Znth (t - 1 ) ps 0) * 2 ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_21_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((INT64_MIN) <= ((Znth (t - 1 ) ps 0) * 2 )) ”
.

Definition sale_count_safety_wit_22 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((t - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t - 1 )) ”
.

Definition sale_count_safety_wit_23 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_24 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sale_count_safety_wit_25 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_26 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps)) )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition sale_count_safety_wit_27 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps)) )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_28 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244351 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244351) ”
.

Definition sale_count_safety_wit_29 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (1 <= m)) (PreH4 : (m <= ((2 * n ) - 1 ))) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (Permutation original values )) (PreH8 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs (n + 1 ) )) (PreH14 : (sale_powers ps (n + 1 ) )) (PreH15 : (sale_inverse_factorials gs u (n + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_30 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((u - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u - 1 )) ”
.

Definition sale_count_safety_wit_31 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_32 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((((Znth u gs 0) * u ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_33 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth u gs 0) * u ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth u gs 0) * u )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth u gs 0) * u ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth u gs 0) * u )) ”
).

Definition sale_count_safety_wit_33_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth u gs 0) * u ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_33_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT64_MIN) <= ((Znth u gs 0) * u )) ”
.

Definition sale_count_safety_wit_34 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_35 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) ((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((u - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u - 1 )) ”
.

Definition sale_count_safety_wit_36 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) ((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_37 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  ((( &( "bad" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_38 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "bad" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_39 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((m - i ) - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((m - i ) - 2 )) ”
.

Definition sale_count_safety_wit_40 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((m - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - i )) ”
.

Definition sale_count_safety_wit_41 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sale_count_safety_wit_42 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "r" ) )) # Int  |-> ((m - i ) - 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sale_count_safety_wit_43 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) >= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |-> ((m - i ) - 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sale_count_safety_wit_44 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) >= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |-> ((m - i ) - 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_45 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((2 * (Znth j values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (Znth j values 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((2 * (Znth j values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (Znth j values 0) )) ”
).

Definition sale_count_safety_wit_45_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((2 * (Znth j values 0) ) <= INT_MAX) ”
.

Definition sale_count_safety_wit_45_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT_MIN) <= (2 * (Znth j values 0) )) ”
.

Definition sale_count_safety_wit_46 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sale_count_safety_wit_47 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (1 <= m)) (PreH4 : (m <= ((2 * n ) - 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (r = ((m - i ) - 2 ))) (PreH8 : (0 <= r)) (PreH9 : (r <= (2 * n ))) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j < n)) (PreH12 : ((j + 1 ) <= boundary)) (PreH13 : (boundary <= n)) (PreH14 : (0 <= bad)) (PreH15 : (bad < 998244353)) (PreH16 : (Permutation original values )) (PreH17 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH21 : (decreasing values )) (PreH22 : (sale_factorials fs (n + 1 ) )) (PreH23 : (sale_powers ps (n + 1 ) )) (PreH24 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH25 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH26 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH27 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_48 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (1 <= m)) (PreH4 : (m <= ((2 * n ) - 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (r = ((m - i ) - 2 ))) (PreH8 : (0 <= r)) (PreH9 : (r <= (2 * n ))) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j < n)) (PreH12 : ((j + 1 ) <= boundary)) (PreH13 : (boundary <= n)) (PreH14 : (0 <= bad)) (PreH15 : (bad < 998244353)) (PreH16 : (Permutation original values )) (PreH17 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH21 : (decreasing values )) (PreH22 : (sale_factorials fs (n + 1 ) )) (PreH23 : (sale_powers ps (n + 1 ) )) (PreH24 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH25 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH26 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH27 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_49 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (boundary - 1 ) values 0) + (Znth j values 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (boundary - 1 ) values 0) + (Znth j values 0) )) ”
).

Definition sale_count_safety_wit_49_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) <= INT_MAX) ”
.

Definition sale_count_safety_wit_49_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT_MIN) <= ((Znth (boundary - 1 ) values 0) + (Znth j values 0) )) ”
.

Definition sale_count_safety_wit_50 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((boundary - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boundary - 1 )) ”
.

Definition sale_count_safety_wit_51 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_52 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) < (Znth i values 0))) (PreH2 : (boundary > (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((boundary - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boundary - 1 )) ”
.

Definition sale_count_safety_wit_53 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) < (Znth i values 0))) (PreH2 : (boundary > (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_54 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH2 : (boundary > (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sale_count_safety_wit_55 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary <= (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sale_count_safety_wit_56 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary <= (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_57 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH2 : (boundary > (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_58 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_59 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (j - 1 ) fs 0) * (Znth r gs 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (j - 1 ) fs 0) * (Znth r gs 0) )) ”
).

Definition sale_count_safety_wit_59_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_59_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT64_MIN) <= ((Znth (j - 1 ) fs 0) * (Znth r gs 0) )) ”
.

Definition sale_count_safety_wit_60 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sale_count_safety_wit_61 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_62 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_63 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_64 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (j - 1 ) fs 0) * (Znth r gs 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (j - 1 ) fs 0) * (Znth r gs 0) )) ”
).

Definition sale_count_safety_wit_64_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_64_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT64_MIN) <= ((Znth (j - 1 ) fs 0) * (Znth r gs 0) )) ”
.

Definition sale_count_safety_wit_65 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sale_count_safety_wit_66 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_67 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_68 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_69 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) )) ”
).

Definition sale_count_safety_wit_69_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_69_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT64_MIN) <= ((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) )) ”
.

Definition sale_count_safety_wit_70 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((j - 1 ) - r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j - 1 ) - r )) ”
.

Definition sale_count_safety_wit_71 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sale_count_safety_wit_72 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_73 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_74 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_75 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) )) ”
).

Definition sale_count_safety_wit_75_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_75_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((INT64_MIN) <= ((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) )) ”
.

Definition sale_count_safety_wit_76 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (((j - 1 ) - r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j - 1 ) - r )) ”
.

Definition sale_count_safety_wit_77 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sale_count_safety_wit_78 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_79 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_80 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_81 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ (((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ (((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) )) ”
).

Definition sale_count_safety_wit_81_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ (((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_81_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ ((INT64_MIN) <= ((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) )) ”
.

Definition sale_count_safety_wit_82 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((n - boundary ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - boundary )) ”
.

Definition sale_count_safety_wit_83 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_84 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_85 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ (((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ (((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) )) ”
).

Definition sale_count_safety_wit_85_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ (((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) <= INT64_MAX) ”
.

Definition sale_count_safety_wit_85_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ ((INT64_MIN) <= ((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) )) ”
.

Definition sale_count_safety_wit_86 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((n - boundary ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - boundary )) ”
.

Definition sale_count_safety_wit_87 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |->_)
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_88 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <> (INT_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_89 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) )) ”
).

Definition sale_count_safety_wit_89_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <= INT_MAX) ”
.

Definition sale_count_safety_wit_89_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ ((INT_MIN) <= (bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) )) ”
.

Definition sale_count_safety_wit_90 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_91 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <> (INT_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_92 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) )) ”
).

Definition sale_count_safety_wit_92_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) <= INT_MAX) ”
.

Definition sale_count_safety_wit_92_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ ((INT_MIN) <= (bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) )) ”
.

Definition sale_count_safety_wit_93 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "term" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "ways" ) )) # Int  |-> (signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)))
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_94 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ))
  **  (IntArray.full a n values )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_95 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ))
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_96 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_97 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_98 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_99 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_100 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_101 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_102 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) <= (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_103 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) <= (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_104 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) <= (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sale_count_safety_wit_105 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) <= (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_106 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sale_count_safety_wit_107 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_108 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) < 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "r" ) )) # Int  |-> ((m - i ) - 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sale_count_safety_wit_109 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) < 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  ((( &( "r" ) )) # Int  |-> ((m - i ) - 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sale_count_safety_wit_110 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((((Znth n ps 0) + 998244353 ) - bad ) <> (INT_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition sale_count_safety_wit_111 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((((Znth n ps 0) + 998244353 ) - bad ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth n ps 0) + 998244353 ) - bad )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((((Znth n ps 0) + 998244353 ) - bad ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth n ps 0) + 998244353 ) - bad )) ”
).

Definition sale_count_safety_wit_111_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((((Znth n ps 0) + 998244353 ) - bad ) <= INT_MAX) ”
.

Definition sale_count_safety_wit_111_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((INT_MIN) <= (((Znth n ps 0) + 998244353 ) - bad )) ”
.

Definition sale_count_safety_wit_112 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((Znth n ps 0) + 998244353 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth n ps 0) + 998244353 )) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((Znth n ps 0) + 998244353 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth n ps 0) + 998244353 )) ”
).

Definition sale_count_safety_wit_112_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (((Znth n ps 0) + 998244353 ) <= INT_MAX) ”
.

Definition sale_count_safety_wit_112_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ ((INT_MIN) <= ((Znth n ps 0) + 998244353 )) ”
.

Definition sale_count_safety_wit_113 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_safety_wit_114 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "bad" ) )) # Int  |-> bad)
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (998244353 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 998244353) ”
.

Definition sale_count_entail_wit_1 :=
(
forall (original: (@list Z)) (oldfac: (@list Z)) (oldinv: (@list Z)) (oldpower: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z)  (PreH1 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))),
  (IntArray.full a n original )
  **  (IntArray.full fac (n + 1 ) oldfac )
  **  (IntArray.full invfac (n + 1 ) oldinv )
  **  (IntArray.full power (n + 1 ) oldpower )
|--
  EX (values: (@list Z))  (fs: (@list Z))  (gs: (@list Z))  (ps: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (0) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < 0)) /\ (0 <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z)  (PreH1 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))),
  TT && emp 
|--
  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < 0)) /\ (0 <= y)) /\ (y < n)) -> (((@Znth Z) (y) (original) (0)) <= ((@Znth Z) (x) (original) (0)))) ”
  &&  “ (decreasing ((@sublist Z) (0) (0) (original)) ) ”
  &&  “ (Permutation original original ) ”
  &&  emp
).

Definition sale_count_entail_wit_1_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z)  (PreH1 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))),
  forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < 0)) /\ (0 <= y)) /\ (y < n)) -> (((@Znth Z) (y) (original) (0)) <= ((@Znth Z) (x) (original) (0))))
.

Definition sale_count_entail_wit_1_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z)  (PreH1 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))),
  (decreasing ((@sublist Z) (0) (0) (original)) )
.

Definition sale_count_entail_wit_1_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z)  (PreH1 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))),
  (Permutation original original )
.

Definition sale_count_entail_wit_2 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= n) ”
  &&  “ (s <= s) ”
  &&  “ (s < (s + 1 )) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values_2)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values_2) (0)) <= ((@Znth Z) (x) (values_2) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < (s + 1 ))) -> (((@Znth Z) (x) (values_2) (0)) <= ((@Znth Z) (s) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z)  (PreH1 : (s < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((s <= x) /\ (x < (s + 1 ))) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (s) (values) (0)))) ”
  &&  emp
).

Definition sale_count_entail_wit_2_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z)  (PreH1 : (s < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  forall (x : Z), (((s <= x) /\ (x < (s + 1 ))) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (s) (values) (0))))
.

Definition sale_count_entail_wit_3_1 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) > (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= n) ”
  &&  “ (s <= q) ”
  &&  “ (q < (q + 1 )) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values_2)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values_2) (0)) <= ((@Znth Z) (x) (values_2) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < (q + 1 ))) -> (((@Znth Z) (x) (values_2) (0)) <= ((@Znth Z) (q) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) > (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((s <= x) /\ (x < (q + 1 ))) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (q) (values) (0)))) ”
  &&  emp
).

Definition sale_count_entail_wit_3_1_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) > (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  forall (x : Z), (((s <= x) /\ (x < (q + 1 ))) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (q) (values) (0))))
.

Definition sale_count_entail_wit_3_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : ((Znth q values 0) <= (Znth pick values 0))) (PreH2 : (q < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= s)) (PreH8 : (s < n)) (PreH9 : ((s + 1 ) <= q)) (PreH10 : (q <= n)) (PreH11 : (s <= pick)) (PreH12 : (pick < q)) (PreH13 : (Permutation original values )) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH15 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH16 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH17 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < (q + 1 )) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values_2)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values_2) (0)) <= ((@Znth Z) (x) (values_2) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < (q + 1 ))) -> (((@Znth Z) (x) (values_2) (0)) <= ((@Znth Z) (pick) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
.

Definition sale_count_entail_wit_4 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n ((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))) )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= n) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) ((s + 1 )) (values_2)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < (s + 1 ))) /\ ((s + 1 ) <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values_2) (0)) <= ((@Znth Z) (x) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < (s + 1 ))) /\ ((s + 1 ) <= y)) /\ (y < n)) -> (((@Znth Z) (y) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0)) <= ((@Znth Z) (x) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0)))) ”
  &&  “ (decreasing ((@sublist Z) (0) ((s + 1 )) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))))) ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0)) <= 1000000000))) ”
  &&  “ (Permutation original ((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))) ) ”
  &&  emp
).

Definition sale_count_entail_wit_4_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < (s + 1 ))) /\ ((s + 1 ) <= y)) /\ (y < n)) -> (((@Znth Z) (y) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0)) <= ((@Znth Z) (x) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0))))
.

Definition sale_count_entail_wit_4_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (decreasing ((@sublist Z) (0) ((s + 1 )) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))))) )
.

Definition sale_count_entail_wit_4_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values))))) (0)) <= 1000000000)))
.

Definition sale_count_entail_wit_4_split_goal_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (Permutation original ((@replace_Znth Z) (pick) ((Znth s values 0)) (((@replace_Znth Z) (s) ((Znth pick values 0)) (values)))) )
.

Definition sale_count_entail_wit_5 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (IntArray.full power (n + 1 ) ((@replace_Znth Z) (0) (1) (ps)) )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (0) (1) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1)) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1)) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 1 ) ”
  &&  “ (sale_powers ps_2 1 ) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  TT && emp 
|--
  “ (sale_powers ((@replace_Znth Z) (0) (1) (ps)) 1 ) ”
  &&  “ (sale_factorials ((@replace_Znth Z) (0) (1) (fs)) 1 ) ”
  &&  “ (decreasing values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1)) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (ps))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (ps))) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1)) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (fs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (fs))) (0)) < 998244353))) ”
  &&  emp
).

Definition sale_count_entail_wit_5_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (sale_powers ((@replace_Znth Z) (0) (1) (ps)) 1 )
.

Definition sale_count_entail_wit_5_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (sale_factorials ((@replace_Znth Z) (0) (1) (fs)) 1 )
.

Definition sale_count_entail_wit_5_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (decreasing values )
.

Definition sale_count_entail_wit_5_split_goal_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  forall (v : Z), (((0 <= v) /\ (v < 1)) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (ps))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (ps))) (0)) < 998244353)))
.

Definition sale_count_entail_wit_5_split_goal_5 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  forall (v : Z), (((0 <= v) /\ (v < 1)) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (fs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (0) (1) (fs))) (0)) < 998244353)))
.

Definition sale_count_entail_wit_6 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps)) )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= (n + 1 )) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (t + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (t + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (t + 1 ) ) ”
  &&  “ (sale_powers ps_2 (t + 1 ) ) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  TT && emp 
|--
  “ (sale_powers ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps)) (t + 1 ) ) ”
  &&  “ (sale_factorials ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) (t + 1 ) ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (t + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps))) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (t + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs))) (0)) < 998244353))) ”
  &&  emp
).

Definition sale_count_entail_wit_6_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (sale_powers ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps)) (t + 1 ) )
.

Definition sale_count_entail_wit_6_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (sale_factorials ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) (t + 1 ) )
.

Definition sale_count_entail_wit_6_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  forall (v : Z), (((0 <= v) /\ (v < (t + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) ps 0) * 2 ) % ( 998244353 ) )) (32))) (ps))) (0)) < 998244353)))
.

Definition sale_count_entail_wit_6_split_goal_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  forall (v : Z), (((0 <= v) /\ (v < (t + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs))) (0)) < 998244353)))
.

Definition sale_count_entail_wit_7 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  (IntArray.full invfac (n + 1 ) ((@replace_Znth Z) (n) (retval) (gs)) )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((n <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 n (n + 1 ) ) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  TT && emp 
|--
  “ (sale_inverse_factorials ((@replace_Znth Z) (n) (retval) (gs)) n (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ forall (v : Z), (((n <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (n) (retval) (gs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (n) (retval) (gs))) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  emp
).

Definition sale_count_entail_wit_7_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  (sale_inverse_factorials ((@replace_Znth Z) (n) (retval) (gs)) n (n + 1 ) )
.

Definition sale_count_entail_wit_7_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  (sale_powers ps (n + 1 ) )
.

Definition sale_count_entail_wit_7_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  (sale_factorials fs (n + 1 ) )
.

Definition sale_count_entail_wit_7_split_goal_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  forall (v : Z), (((n <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) (n) (retval) (gs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) (n) (retval) (gs))) (0)) < 998244353)))
.

Definition sale_count_entail_wit_7_split_goal_5 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))
.

Definition sale_count_entail_wit_7_split_goal_6 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))
.

Definition sale_count_entail_wit_8 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) ((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= (u - 1 )) ”
  &&  “ ((u - 1 ) <= n) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), ((((u - 1 ) <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 (u - 1 ) (n + 1 ) ) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  TT && emp 
|--
  “ (sale_inverse_factorials ((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs)) (u - 1 ) (n + 1 ) ) ”
  &&  “ forall (v : Z), ((((u - 1 ) <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs))) (0)) < 998244353))) ”
  &&  emp
).

Definition sale_count_entail_wit_8_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (sale_inverse_factorials ((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs)) (u - 1 ) (n + 1 ) )
.

Definition sale_count_entail_wit_8_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  forall (v : Z), ((((u - 1 ) <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs))) (0))) /\ (((@Znth Z) (v) (((@replace_Znth Z) ((u - 1 )) ((signed_last_nbits ((((Znth u gs 0) * u ) % ( 998244353 ) )) (32))) (gs))) (0)) < 998244353)))
.

Definition sale_count_entail_wit_9 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (0 = (sale_bad_prefix (values_2) (m) (0) ((0 + 1 )))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  TT && emp 
|--
  “ (0 = (sale_bad_prefix (values) (m) (0) ((0 + 1 )))) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  emp
).

Definition sale_count_entail_wit_9_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (0 = (sale_bad_prefix (values) (m) (0) ((0 + 1 ))))
.

Definition sale_count_entail_wit_9_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (sale_inverse_factorials gs 0 (n + 1 ) )
.

Definition sale_count_entail_wit_9_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))
.

Definition sale_count_entail_wit_10 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) >= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((m - i ) - 2 ) = ((m - i ) - 2 )) ”
  &&  “ (0 <= ((m - i ) - 2 )) ”
  &&  “ (((m - i ) - 2 ) <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) ((i + 1 )))) ”
  &&  “ forall (x : Z), (((n <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((i + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) >= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  TT && emp 
|--
  “ forall (x : Z), (((n <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((i + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  emp
).

Definition sale_count_entail_wit_10_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) >= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  forall (x : Z), (((n <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((i + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_11 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) > (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values_2) (0)) > ((@Znth Z) (j) (values_2) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values_2) (0)) ) > ((@Znth Z) (i) (values_2) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (j) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) > (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  emp
).

Definition sale_count_entail_wit_11_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) > (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_11_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) > (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  ((j + 1 ) <= boundary)
.

Definition sale_count_entail_wit_12 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) < (Znth i values 0))) (PreH2 : (boundary > (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= (boundary - 1 )) ”
  &&  “ ((boundary - 1 ) <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values_2) (0)) > ((@Znth Z) (j) (values_2) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values_2) (0)) ) > ((@Znth Z) (i) (values_2) (0))) ”
  &&  “ forall (x : Z), ((((boundary - 1 ) <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (j) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
.

Definition sale_count_entail_wit_13_1 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) )) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) = (sale_bad_prefix (values_2) (m) (i) ((j + 1 )))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) = (sale_bad_prefix (values) (m) (i) ((j + 1 )))) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) )) ”
  &&  emp
).

Definition sale_count_entail_wit_13_1_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_13_1_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) = (sale_bad_prefix (values) (m) (i) ((j + 1 ))))
.

Definition sale_count_entail_wit_13_1_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) < 998244353)
.

Definition sale_count_entail_wit_13_1_split_goal_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (0 <= ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ))
.

Definition sale_count_entail_wit_13_2 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) )) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth r gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - r ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) = (sale_bad_prefix (values_2) (m) (i) ((j + 1 )))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) = (sale_bad_prefix (values) (m) (i) ((j + 1 )))) ”
  &&  “ (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) )) ”
  &&  emp
).

Definition sale_count_entail_wit_13_2_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_13_2_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) = (sale_bad_prefix (values) (m) (i) ((j + 1 ))))
.

Definition sale_count_entail_wit_13_2_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ) < 998244353)
.

Definition sale_count_entail_wit_13_2_split_goal_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (0 <= ((bad + (signed_last_nbits ((((signed_last_nbits ((((signed_last_nbits ((((Znth (j - 1 ) fs 0) * (Znth ((m - i ) - 2 ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth ((j - 1 ) - ((m - i ) - 2 ) ) gs 0) ) % ( 998244353 ) )) (32)) * (Znth (n - boundary ) ps 0) ) % ( 998244353 ) )) (32)) ) % ( 998244353 ) ))
.

Definition sale_count_entail_wit_13_3 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) ((j + 1 )))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 )))) ”
  &&  emp
).

Definition sale_count_entail_wit_13_3_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_13_3_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 ))))
.

Definition sale_count_entail_wit_13_4 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) ((j + 1 )))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 )))) ”
  &&  emp
).

Definition sale_count_entail_wit_13_4_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_13_4_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r > (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 ))))
.

Definition sale_count_entail_wit_13_5 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) <= (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) ((j + 1 )))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) <= (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 )))) ”
  &&  emp
).

Definition sale_count_entail_wit_13_5_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) <= (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_13_5_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) <= (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 ))))
.

Definition sale_count_entail_wit_13_6 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) <= (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) (i) ((j + 1 )))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values_2) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values_2) (0)) ) < ((@Znth Z) (i) (values_2) (0)))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) <= (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 )))) ”
  &&  emp
).

Definition sale_count_entail_wit_13_6_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) <= (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (((j + 1 ) - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))
.

Definition sale_count_entail_wit_13_6_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((2 * (Znth j values 0) ) <= (Znth i values 0))) (PreH2 : ((Znth i values 0) > (Znth j values 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (bad = (sale_bad_prefix (values) (m) (i) ((j + 1 ))))
.

Definition sale_count_entail_wit_14_1 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) ((i + 1 )) (((i + 1 ) + 1 )))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  TT && emp 
|--
  “ (bad = (sale_bad_prefix (values) (m) ((i + 1 )) (((i + 1 ) + 1 )))) ”
  &&  emp
).

Definition sale_count_entail_wit_14_1_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (bad = (sale_bad_prefix (values) (m) ((i + 1 )) (((i + 1 ) + 1 ))))
.

Definition sale_count_entail_wit_14_2 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) < 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values_2 ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values_2) (0))) /\ (((@Znth Z) (v) (values_2) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs_2) (0))) /\ (((@Znth Z) (v) (fs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs_2) (0))) /\ (((@Znth Z) (v) (gs_2) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps_2) (0))) /\ (((@Znth Z) (v) (ps_2) (0)) < 998244353))) ”
  &&  “ (decreasing values_2 ) ”
  &&  “ (sale_factorials fs_2 (n + 1 ) ) ”
  &&  “ (sale_powers ps_2 (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs_2 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values_2) (m) ((i + 1 )) (((i + 1 ) + 1 )))) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) < 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  TT && emp 
|--
  “ (bad = (sale_bad_prefix (values) (m) ((i + 1 )) (((i + 1 ) + 1 )))) ”
  &&  emp
).

Definition sale_count_entail_wit_14_2_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (((m - i ) - 2 ) < 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= bad)) (PreH10 : (bad < 998244353)) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs (n + 1 ) )) (PreH18 : (sale_powers ps (n + 1 ) )) (PreH19 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH20 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (bad = (sale_bad_prefix (values) (m) ((i + 1 )) (((i + 1 ) + 1 ))))
.

Definition sale_count_return_wit_1 :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  EX (values_2: (@list Z))  (fs_2: (@list Z))  (gs_2: (@list Z))  (ps_2: (@list Z)) ,
  “ (Permutation original values_2 ) ”
  &&  “ (optimal_pricing_count original m ((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ) ) ”
  &&  “ (0 <= ((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) )) ”
  &&  “ (((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ) < 998244353) ”
  &&  (IntArray.full a n values_2 )
  **  (IntArray.full fac (n + 1 ) fs_2 )
  **  (IntArray.full invfac (n + 1 ) gs_2 )
  **  (IntArray.full power (n + 1 ) ps_2 )
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  TT && emp 
|--
  “ (((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) )) ”
  &&  “ (optimal_pricing_count original m ((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ) ) ”
  &&  emp
).

Definition sale_count_return_wit_1_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ) < 998244353)
.

Definition sale_count_return_wit_1_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (0 <= ((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ))
.

Definition sale_count_return_wit_1_split_goal_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (optimal_pricing_count original m ((((Znth n ps 0) + 998244353 ) - bad ) % ( 998244353 ) ) )
.

Definition sale_count_partial_solve_wit_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (q < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= q) ”
  &&  “ (q <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < q) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0)))) ”
  &&  (((a + (q * sizeof(INT)))) # Int  |-> (Znth q values 0))
  **  (IntArray.missing_i a q 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (q < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= q) ”
  &&  “ (q <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < q) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0)))) ”
  &&  (((a + (pick * sizeof(INT)))) # Int  |-> (Znth pick values 0))
  **  (IntArray.missing_i a pick 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_3 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (q >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= q) ”
  &&  “ (q <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < q) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0)))) ”
  &&  (((a + (s * sizeof(INT)))) # Int  |-> (Znth s values 0))
  **  (IntArray.missing_i a s 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_4 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (q >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= q) ”
  &&  “ (q <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < q) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0)))) ”
  &&  (((a + (pick * sizeof(INT)))) # Int  |-> (Znth pick values 0))
  **  (IntArray.missing_i a pick 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_5 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (q >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= q) ”
  &&  “ (q <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < q) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0)))) ”
  &&  (((a + (s * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a s 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_6 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z) (q: Z) (pick: Z)  (PreH1 : (q >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s < n)) (PreH8 : ((s + 1 ) <= q)) (PreH9 : (q <= n)) (PreH10 : (s <= pick)) (PreH11 : (pick < q)) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH15 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))) (PreH16 : forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0))))),
  (IntArray.full a n ((@replace_Znth Z) (s) ((Znth pick values 0)) (values)) )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (q >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < n) ”
  &&  “ ((s + 1 ) <= q) ”
  &&  “ (q <= n) ”
  &&  “ (s <= pick) ”
  &&  “ (pick < q) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  “ forall (x : Z), (((s <= x) /\ (x < q)) -> (((@Znth Z) (x) (values) (0)) <= ((@Znth Z) (pick) (values) (0)))) ”
  &&  (((a + (pick * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a pick 0 n ((@replace_Znth Z) (s) ((Znth pick values 0)) (values)) )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_7 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (s >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  (((fac + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i fac 0 0 (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_8 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (s: Z)  (PreH1 : (s >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= s)) (PreH7 : (s <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : (decreasing ((@sublist Z) (0) (s) (values)) )) (PreH11 : forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0))))),
  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (0) (1) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (s >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ (decreasing ((@sublist Z) (0) (s) (values)) ) ”
  &&  “ forall (x : Z), forall (y : Z), (((((0 <= x) /\ (x < s)) /\ (s <= y)) /\ (y < n)) -> (((@Znth Z) (y) (values) (0)) <= ((@Znth Z) (x) (values) (0)))) ”
  &&  (((power + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i power 0 0 (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (0) (1) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
.

Definition sale_count_partial_solve_wit_9 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (t <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (((fac + ((t - 1 ) * sizeof(INT)))) # Int  |-> (Znth (t - 1 ) fs 0))
  **  (IntArray.missing_i fac (t - 1 ) 0 (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_10 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (t <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (((fac + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i fac t 0 (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_11 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (t <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (((power + ((t - 1 ) * sizeof(INT)))) # Int  |-> (Znth (t - 1 ) ps 0))
  **  (IntArray.missing_i power (t - 1 ) 0 (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
.

Definition sale_count_partial_solve_wit_12 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full power (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
|--
  “ (t <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (((power + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i power t 0 (n + 1 ) ps )
  **  (IntArray.full fac (n + 1 ) ((@replace_Znth Z) (t) ((signed_last_nbits ((((Znth (t - 1 ) fs 0) * t ) % ( 998244353 ) )) (32))) (fs)) )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
.

Definition sale_count_partial_solve_wit_13 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (t > n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (((fac + (n * sizeof(INT)))) # Int  |-> (Znth n fs 0))
  **  (IntArray.missing_i fac n 0 (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_14_pure :=
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((Znth n fs 0) < 998244353) ”
  &&  “ (0 <= (Znth n fs 0)) ”
) \/
(
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (m >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (t > n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 5000)) (PreH8 : (1 <= m)) (PreH9 : (m <= ((2 * n ) - 1 ))) (PreH10 : (1 <= t)) (PreH11 : (t <= (n + 1 ))) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs t )) (PreH18 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= (Znth n fs 0)) ”
  &&  “ ((Znth n fs 0) < 998244353) ”
).

Definition sale_count_partial_solve_wit_14_pure_split_goal_1 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (m >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (t > n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 5000)) (PreH8 : (1 <= m)) (PreH9 : (m <= ((2 * n ) - 1 ))) (PreH10 : (1 <= t)) (PreH11 : (t <= (n + 1 ))) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs t )) (PreH18 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (0 <= (Znth n fs 0)) ”
.

Definition sale_count_partial_solve_wit_14_pure_split_goal_2 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (m >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (t > n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 5000)) (PreH8 : (1 <= m)) (PreH9 : (m <= ((2 * n ) - 1 ))) (PreH10 : (1 <= t)) (PreH11 : (t <= (n + 1 ))) (PreH12 : (Permutation original values )) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH15 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH16 : (decreasing values )) (PreH17 : (sale_factorials fs t )) (PreH18 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "fac" ) )) # Ptr  |-> fac)
  **  ((( &( "invfac" ) )) # Ptr  |-> invfac)
  **  ((( &( "power" ) )) # Ptr  |-> power)
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((Znth n fs 0) < 998244353) ”
.

Definition sale_count_partial_solve_wit_14_aux :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z)  (PreH1 : (t > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (1 <= t)) (PreH7 : (t <= (n + 1 ))) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : (decreasing values )) (PreH13 : (sale_factorials fs t )) (PreH14 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((Znth n fs 0) = (Znth n fs 0)) ”
  &&  “ (998244351 = 998244351) ”
  &&  “ (0 <= (Znth n fs 0)) ”
  &&  “ ((Znth n fs 0) < 998244353) ”
  &&  “ (0 <= 998244351) ”
  &&  “ (998244351 <= 998244351) ”
  &&  “ (t > n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_14 := sale_count_partial_solve_wit_14_pure -> sale_count_partial_solve_wit_14_aux.

Definition sale_count_partial_solve_wit_15 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (t: Z) (retval: Z)  (PreH1 : (retval = (sale_modpow ((Znth n fs 0)) (998244351)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (t > n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 5000)) (PreH7 : (1 <= m)) (PreH8 : (m <= ((2 * n ) - 1 ))) (PreH9 : (1 <= t)) (PreH10 : (t <= (n + 1 ))) (PreH11 : (Permutation original values )) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs t )) (PreH17 : (sale_powers ps t )),
  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (retval = (sale_modpow ((Znth n fs 0)) (998244351))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  “ (t > n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= (n + 1 )) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < t)) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs t ) ”
  &&  “ (sale_powers ps t ) ”
  &&  (((invfac + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i invfac n 0 (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_16 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (u > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs u (n + 1 ) ) ”
  &&  (((invfac + (u * sizeof(INT)))) # Int  |-> (Znth u gs 0))
  **  (IntArray.missing_i invfac u 0 (n + 1 ) gs )
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_17 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (u: Z)  (PreH1 : (u > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (Permutation original values )) (PreH9 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH10 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH12 : forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH13 : (decreasing values )) (PreH14 : (sale_factorials fs (n + 1 ) )) (PreH15 : (sale_powers ps (n + 1 ) )) (PreH16 : (sale_inverse_factorials gs u (n + 1 ) )),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (u > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((u <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs u (n + 1 ) ) ”
  &&  (((invfac + ((u - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i invfac (u - 1 ) 0 (n + 1 ) gs )
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_18 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_19 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j values 0))
  **  (IntArray.missing_i a j 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_20 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((Znth i values 0) > (Znth j values 0)) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j values 0))
  **  (IntArray.missing_i a j 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_21 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : ((Znth i values 0) > (Znth j values 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ ((Znth i values 0) > (Znth j values 0)) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) ((j - 1 )) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_22 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + ((boundary - 1 ) * sizeof(INT)))) # Int  |-> (Znth (boundary - 1 ) values 0))
  **  (IntArray.missing_i a (boundary - 1 ) 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_23 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j values 0))
  **  (IntArray.missing_i a j 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_24 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (boundary > (j + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (r = ((m - i ) - 2 ))) (PreH9 : (0 <= r)) (PreH10 : (r <= (2 * n ))) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j < n)) (PreH13 : ((j + 1 ) <= boundary)) (PreH14 : (boundary <= n)) (PreH15 : (0 <= bad)) (PreH16 : (bad < 998244353)) (PreH17 : (Permutation original values )) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH22 : (decreasing values )) (PreH23 : (sale_factorials fs (n + 1 ) )) (PreH24 : (sale_powers ps (n + 1 ) )) (PreH25 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH26 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH27 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH28 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH29 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_25 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (boundary <= (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((fac + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) fs 0))
  **  (IntArray.missing_i fac (j - 1 ) 0 (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_26 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (boundary <= (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((invfac + (r * sizeof(INT)))) # Int  |-> (Znth r gs 0))
  **  (IntArray.missing_i invfac r 0 (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_27 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0)) ”
  &&  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((fac + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) fs 0))
  **  (IntArray.missing_i fac (j - 1 ) 0 (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_28 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0)) ”
  &&  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((invfac + (r * sizeof(INT)))) # Int  |-> (Znth r gs 0))
  **  (IntArray.missing_i invfac r 0 (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_29 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (boundary <= (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((invfac + (((j - 1 ) - r ) * sizeof(INT)))) # Int  |-> (Znth ((j - 1 ) - r ) gs 0))
  **  (IntArray.missing_i invfac ((j - 1 ) - r ) 0 (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_30 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0)) ”
  &&  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((invfac + (((j - 1 ) - r ) * sizeof(INT)))) # Int  |-> (Znth ((j - 1 ) - r ) gs 0))
  **  (IntArray.missing_i invfac ((j - 1 ) - r ) 0 (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
.

Definition sale_count_partial_solve_wit_31 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (boundary <= (j + 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (1 <= m)) (PreH6 : (m <= ((2 * n ) - 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (r = ((m - i ) - 2 ))) (PreH10 : (0 <= r)) (PreH11 : (r <= (2 * n ))) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j < n)) (PreH14 : ((j + 1 ) <= boundary)) (PreH15 : (boundary <= n)) (PreH16 : (0 <= bad)) (PreH17 : (bad < 998244353)) (PreH18 : (Permutation original values )) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH23 : (decreasing values )) (PreH24 : (sale_factorials fs (n + 1 ) )) (PreH25 : (sale_powers ps (n + 1 ) )) (PreH26 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH27 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH28 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH29 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH30 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (boundary <= (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((power + ((n - boundary ) * sizeof(INT)))) # Int  |-> (Znth (n - boundary ) ps 0))
  **  (IntArray.missing_i power (n - boundary ) 0 (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
.

Definition sale_count_partial_solve_wit_32 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (r: Z) (j: Z) (boundary: Z) (bad: Z)  (PreH1 : (r <= (j - 1 ))) (PreH2 : (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0))) (PreH3 : (boundary > (j + 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (1 <= m)) (PreH7 : (m <= ((2 * n ) - 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (r = ((m - i ) - 2 ))) (PreH11 : (0 <= r)) (PreH12 : (r <= (2 * n ))) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j < n)) (PreH15 : ((j + 1 ) <= boundary)) (PreH16 : (boundary <= n)) (PreH17 : (0 <= bad)) (PreH18 : (bad < 998244353)) (PreH19 : (Permutation original values )) (PreH20 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH24 : (decreasing values )) (PreH25 : (sale_factorials fs (n + 1 ) )) (PreH26 : (sale_powers ps (n + 1 ) )) (PreH27 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH28 : (bad = (sale_bad_prefix (values) (m) (i) (j)))) (PreH29 : (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0)))) (PreH30 : ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0)))) (PreH31 : forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0))))),
  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (r <= (j - 1 )) ”
  &&  “ (((Znth (boundary - 1 ) values 0) + (Znth j values 0) ) >= (Znth i values 0)) ”
  &&  “ (boundary > (j + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (r = ((m - i ) - 2 )) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= (2 * n )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j < n) ”
  &&  “ ((j + 1 ) <= boundary) ”
  &&  “ (boundary <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) (j))) ”
  &&  “ (((@Znth Z) (i) (values) (0)) > ((@Znth Z) (j) (values) (0))) ”
  &&  “ ((2 * ((@Znth Z) (j) (values) (0)) ) > ((@Znth Z) (i) (values) (0))) ”
  &&  “ forall (x : Z), (((boundary <= x) /\ (x < n)) -> ((((@Znth Z) (x) (values) (0)) + ((@Znth Z) (j) (values) (0)) ) < ((@Znth Z) (i) (values) (0)))) ”
  &&  (((power + ((n - boundary ) * sizeof(INT)))) # Int  |-> (Znth (n - boundary ) ps 0))
  **  (IntArray.missing_i power (n - boundary ) 0 (n + 1 ) ps )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full a n values )
.

Definition sale_count_partial_solve_wit_33 :=
forall (original: (@list Z)) (n: Z) (m: Z) (a: Z) (fac: Z) (invfac: Z) (power: Z) (values: (@list Z)) (fs: (@list Z)) (gs: (@list Z)) (ps: (@list Z)) (i: Z) (bad: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (1 <= m)) (PreH5 : (m <= ((2 * n ) - 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= bad)) (PreH9 : (bad < 998244353)) (PreH10 : (Permutation original values )) (PreH11 : forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000)))) (PreH12 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353)))) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353)))) (PreH14 : forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353)))) (PreH15 : (decreasing values )) (PreH16 : (sale_factorials fs (n + 1 ) )) (PreH17 : (sale_powers ps (n + 1 ) )) (PreH18 : (sale_inverse_factorials gs 0 (n + 1 ) )) (PreH19 : (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 ))))),
  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )
|--
  “ (i >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= bad) ”
  &&  “ (bad < 998244353) ”
  &&  “ (Permutation original values ) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (values) (0))) /\ (((@Znth Z) (v) (values) (0)) <= 1000000000))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (fs) (0))) /\ (((@Znth Z) (v) (fs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (gs) (0))) /\ (((@Znth Z) (v) (gs) (0)) < 998244353))) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (n + 1 ))) -> ((0 <= ((@Znth Z) (v) (ps) (0))) /\ (((@Znth Z) (v) (ps) (0)) < 998244353))) ”
  &&  “ (decreasing values ) ”
  &&  “ (sale_factorials fs (n + 1 ) ) ”
  &&  “ (sale_powers ps (n + 1 ) ) ”
  &&  “ (sale_inverse_factorials gs 0 (n + 1 ) ) ”
  &&  “ (bad = (sale_bad_prefix (values) (m) (i) ((i + 1 )))) ”
  &&  (((power + (n * sizeof(INT)))) # Int  |-> (Znth n ps 0))
  **  (IntArray.missing_i power n 0 (n + 1 ) ps )
  **  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
.

Module Type VC_Correct.


Axiom proof_of_sale_power_safety_wit_1 : sale_power_safety_wit_1.
Axiom proof_of_sale_power_safety_wit_2 : sale_power_safety_wit_2.
Axiom proof_of_sale_power_safety_wit_3 : sale_power_safety_wit_3.
Axiom proof_of_sale_power_safety_wit_4 : sale_power_safety_wit_4.
Axiom proof_of_sale_power_safety_wit_5 : sale_power_safety_wit_5.
Axiom proof_of_sale_power_safety_wit_6 : sale_power_safety_wit_6.
Axiom proof_of_sale_power_safety_wit_7 : sale_power_safety_wit_7.
Axiom proof_of_sale_power_safety_wit_8 : sale_power_safety_wit_8.
Axiom proof_of_sale_power_safety_wit_9 : sale_power_safety_wit_9.
Axiom proof_of_sale_power_safety_wit_10 : sale_power_safety_wit_10.
Axiom proof_of_sale_power_safety_wit_11 : sale_power_safety_wit_11.
Axiom proof_of_sale_power_safety_wit_12 : sale_power_safety_wit_12.
Axiom proof_of_sale_power_safety_wit_13 : sale_power_safety_wit_13.
Axiom proof_of_sale_power_safety_wit_14 : sale_power_safety_wit_14.
Axiom proof_of_sale_power_safety_wit_15 : sale_power_safety_wit_15.
Axiom proof_of_sale_power_safety_wit_16 : sale_power_safety_wit_16.
Axiom proof_of_sale_power_safety_wit_17 : sale_power_safety_wit_17.
Axiom proof_of_sale_power_safety_wit_18 : sale_power_safety_wit_18.
Axiom proof_of_sale_power_entail_wit_1 : sale_power_entail_wit_1.
Axiom proof_of_sale_power_entail_wit_2_1 : sale_power_entail_wit_2_1.
Axiom proof_of_sale_power_entail_wit_2_2 : sale_power_entail_wit_2_2.
Axiom proof_of_sale_power_return_wit_1 : sale_power_return_wit_1.
Axiom proof_of_sale_count_safety_wit_1 : sale_count_safety_wit_1.
Axiom proof_of_sale_count_safety_wit_2 : sale_count_safety_wit_2.
Axiom proof_of_sale_count_safety_wit_3 : sale_count_safety_wit_3.
Axiom proof_of_sale_count_safety_wit_4 : sale_count_safety_wit_4.
Axiom proof_of_sale_count_safety_wit_5 : sale_count_safety_wit_5.
Axiom proof_of_sale_count_safety_wit_6 : sale_count_safety_wit_6.
Axiom proof_of_sale_count_safety_wit_7 : sale_count_safety_wit_7.
Axiom proof_of_sale_count_safety_wit_8 : sale_count_safety_wit_8.
Axiom proof_of_sale_count_safety_wit_9 : sale_count_safety_wit_9.
Axiom proof_of_sale_count_safety_wit_10 : sale_count_safety_wit_10.
Axiom proof_of_sale_count_safety_wit_11 : sale_count_safety_wit_11.
Axiom proof_of_sale_count_safety_wit_12 : sale_count_safety_wit_12.
Axiom proof_of_sale_count_safety_wit_13 : sale_count_safety_wit_13.
Axiom proof_of_sale_count_safety_wit_14 : sale_count_safety_wit_14.
Axiom proof_of_sale_count_safety_wit_15 : sale_count_safety_wit_15.
Axiom proof_of_sale_count_safety_wit_16 : sale_count_safety_wit_16.
Axiom proof_of_sale_count_safety_wit_17 : sale_count_safety_wit_17.
Axiom proof_of_sale_count_safety_wit_18 : sale_count_safety_wit_18.
Axiom proof_of_sale_count_safety_wit_19 : sale_count_safety_wit_19.
Axiom proof_of_sale_count_safety_wit_20 : sale_count_safety_wit_20.
Axiom proof_of_sale_count_safety_wit_21 : sale_count_safety_wit_21.
Axiom proof_of_sale_count_safety_wit_22 : sale_count_safety_wit_22.
Axiom proof_of_sale_count_safety_wit_23 : sale_count_safety_wit_23.
Axiom proof_of_sale_count_safety_wit_24 : sale_count_safety_wit_24.
Axiom proof_of_sale_count_safety_wit_25 : sale_count_safety_wit_25.
Axiom proof_of_sale_count_safety_wit_26 : sale_count_safety_wit_26.
Axiom proof_of_sale_count_safety_wit_27 : sale_count_safety_wit_27.
Axiom proof_of_sale_count_safety_wit_28 : sale_count_safety_wit_28.
Axiom proof_of_sale_count_safety_wit_29 : sale_count_safety_wit_29.
Axiom proof_of_sale_count_safety_wit_30 : sale_count_safety_wit_30.
Axiom proof_of_sale_count_safety_wit_31 : sale_count_safety_wit_31.
Axiom proof_of_sale_count_safety_wit_32 : sale_count_safety_wit_32.
Axiom proof_of_sale_count_safety_wit_33 : sale_count_safety_wit_33.
Axiom proof_of_sale_count_safety_wit_34 : sale_count_safety_wit_34.
Axiom proof_of_sale_count_safety_wit_35 : sale_count_safety_wit_35.
Axiom proof_of_sale_count_safety_wit_36 : sale_count_safety_wit_36.
Axiom proof_of_sale_count_safety_wit_37 : sale_count_safety_wit_37.
Axiom proof_of_sale_count_safety_wit_38 : sale_count_safety_wit_38.
Axiom proof_of_sale_count_safety_wit_39 : sale_count_safety_wit_39.
Axiom proof_of_sale_count_safety_wit_40 : sale_count_safety_wit_40.
Axiom proof_of_sale_count_safety_wit_41 : sale_count_safety_wit_41.
Axiom proof_of_sale_count_safety_wit_42 : sale_count_safety_wit_42.
Axiom proof_of_sale_count_safety_wit_43 : sale_count_safety_wit_43.
Axiom proof_of_sale_count_safety_wit_44 : sale_count_safety_wit_44.
Axiom proof_of_sale_count_safety_wit_45 : sale_count_safety_wit_45.
Axiom proof_of_sale_count_safety_wit_46 : sale_count_safety_wit_46.
Axiom proof_of_sale_count_safety_wit_47 : sale_count_safety_wit_47.
Axiom proof_of_sale_count_safety_wit_48 : sale_count_safety_wit_48.
Axiom proof_of_sale_count_safety_wit_49 : sale_count_safety_wit_49.
Axiom proof_of_sale_count_safety_wit_50 : sale_count_safety_wit_50.
Axiom proof_of_sale_count_safety_wit_51 : sale_count_safety_wit_51.
Axiom proof_of_sale_count_safety_wit_52 : sale_count_safety_wit_52.
Axiom proof_of_sale_count_safety_wit_53 : sale_count_safety_wit_53.
Axiom proof_of_sale_count_safety_wit_54 : sale_count_safety_wit_54.
Axiom proof_of_sale_count_safety_wit_55 : sale_count_safety_wit_55.
Axiom proof_of_sale_count_safety_wit_56 : sale_count_safety_wit_56.
Axiom proof_of_sale_count_safety_wit_57 : sale_count_safety_wit_57.
Axiom proof_of_sale_count_safety_wit_58 : sale_count_safety_wit_58.
Axiom proof_of_sale_count_safety_wit_59 : sale_count_safety_wit_59.
Axiom proof_of_sale_count_safety_wit_60 : sale_count_safety_wit_60.
Axiom proof_of_sale_count_safety_wit_61 : sale_count_safety_wit_61.
Axiom proof_of_sale_count_safety_wit_62 : sale_count_safety_wit_62.
Axiom proof_of_sale_count_safety_wit_63 : sale_count_safety_wit_63.
Axiom proof_of_sale_count_safety_wit_64 : sale_count_safety_wit_64.
Axiom proof_of_sale_count_safety_wit_65 : sale_count_safety_wit_65.
Axiom proof_of_sale_count_safety_wit_66 : sale_count_safety_wit_66.
Axiom proof_of_sale_count_safety_wit_67 : sale_count_safety_wit_67.
Axiom proof_of_sale_count_safety_wit_68 : sale_count_safety_wit_68.
Axiom proof_of_sale_count_safety_wit_69 : sale_count_safety_wit_69.
Axiom proof_of_sale_count_safety_wit_70 : sale_count_safety_wit_70.
Axiom proof_of_sale_count_safety_wit_71 : sale_count_safety_wit_71.
Axiom proof_of_sale_count_safety_wit_72 : sale_count_safety_wit_72.
Axiom proof_of_sale_count_safety_wit_73 : sale_count_safety_wit_73.
Axiom proof_of_sale_count_safety_wit_74 : sale_count_safety_wit_74.
Axiom proof_of_sale_count_safety_wit_75 : sale_count_safety_wit_75.
Axiom proof_of_sale_count_safety_wit_76 : sale_count_safety_wit_76.
Axiom proof_of_sale_count_safety_wit_77 : sale_count_safety_wit_77.
Axiom proof_of_sale_count_safety_wit_78 : sale_count_safety_wit_78.
Axiom proof_of_sale_count_safety_wit_79 : sale_count_safety_wit_79.
Axiom proof_of_sale_count_safety_wit_80 : sale_count_safety_wit_80.
Axiom proof_of_sale_count_safety_wit_81 : sale_count_safety_wit_81.
Axiom proof_of_sale_count_safety_wit_82 : sale_count_safety_wit_82.
Axiom proof_of_sale_count_safety_wit_83 : sale_count_safety_wit_83.
Axiom proof_of_sale_count_safety_wit_84 : sale_count_safety_wit_84.
Axiom proof_of_sale_count_safety_wit_85 : sale_count_safety_wit_85.
Axiom proof_of_sale_count_safety_wit_86 : sale_count_safety_wit_86.
Axiom proof_of_sale_count_safety_wit_87 : sale_count_safety_wit_87.
Axiom proof_of_sale_count_safety_wit_88 : sale_count_safety_wit_88.
Axiom proof_of_sale_count_safety_wit_89 : sale_count_safety_wit_89.
Axiom proof_of_sale_count_safety_wit_90 : sale_count_safety_wit_90.
Axiom proof_of_sale_count_safety_wit_91 : sale_count_safety_wit_91.
Axiom proof_of_sale_count_safety_wit_92 : sale_count_safety_wit_92.
Axiom proof_of_sale_count_safety_wit_93 : sale_count_safety_wit_93.
Axiom proof_of_sale_count_safety_wit_94 : sale_count_safety_wit_94.
Axiom proof_of_sale_count_safety_wit_95 : sale_count_safety_wit_95.
Axiom proof_of_sale_count_safety_wit_96 : sale_count_safety_wit_96.
Axiom proof_of_sale_count_safety_wit_97 : sale_count_safety_wit_97.
Axiom proof_of_sale_count_safety_wit_98 : sale_count_safety_wit_98.
Axiom proof_of_sale_count_safety_wit_99 : sale_count_safety_wit_99.
Axiom proof_of_sale_count_safety_wit_100 : sale_count_safety_wit_100.
Axiom proof_of_sale_count_safety_wit_101 : sale_count_safety_wit_101.
Axiom proof_of_sale_count_safety_wit_102 : sale_count_safety_wit_102.
Axiom proof_of_sale_count_safety_wit_103 : sale_count_safety_wit_103.
Axiom proof_of_sale_count_safety_wit_104 : sale_count_safety_wit_104.
Axiom proof_of_sale_count_safety_wit_105 : sale_count_safety_wit_105.
Axiom proof_of_sale_count_safety_wit_106 : sale_count_safety_wit_106.
Axiom proof_of_sale_count_safety_wit_107 : sale_count_safety_wit_107.
Axiom proof_of_sale_count_safety_wit_108 : sale_count_safety_wit_108.
Axiom proof_of_sale_count_safety_wit_109 : sale_count_safety_wit_109.
Axiom proof_of_sale_count_safety_wit_110 : sale_count_safety_wit_110.
Axiom proof_of_sale_count_safety_wit_111 : sale_count_safety_wit_111.
Axiom proof_of_sale_count_safety_wit_112 : sale_count_safety_wit_112.
Axiom proof_of_sale_count_safety_wit_113 : sale_count_safety_wit_113.
Axiom proof_of_sale_count_safety_wit_114 : sale_count_safety_wit_114.
Axiom proof_of_sale_count_entail_wit_1 : sale_count_entail_wit_1.
Axiom proof_of_sale_count_entail_wit_2 : sale_count_entail_wit_2.
Axiom proof_of_sale_count_entail_wit_3_1 : sale_count_entail_wit_3_1.
Axiom proof_of_sale_count_entail_wit_3_2 : sale_count_entail_wit_3_2.
Axiom proof_of_sale_count_entail_wit_4 : sale_count_entail_wit_4.
Axiom proof_of_sale_count_entail_wit_5 : sale_count_entail_wit_5.
Axiom proof_of_sale_count_entail_wit_6 : sale_count_entail_wit_6.
Axiom proof_of_sale_count_entail_wit_7 : sale_count_entail_wit_7.
Axiom proof_of_sale_count_entail_wit_8 : sale_count_entail_wit_8.
Axiom proof_of_sale_count_entail_wit_9 : sale_count_entail_wit_9.
Axiom proof_of_sale_count_entail_wit_10 : sale_count_entail_wit_10.
Axiom proof_of_sale_count_entail_wit_11 : sale_count_entail_wit_11.
Axiom proof_of_sale_count_entail_wit_12 : sale_count_entail_wit_12.
Axiom proof_of_sale_count_entail_wit_13_1 : sale_count_entail_wit_13_1.
Axiom proof_of_sale_count_entail_wit_13_2 : sale_count_entail_wit_13_2.
Axiom proof_of_sale_count_entail_wit_13_3 : sale_count_entail_wit_13_3.
Axiom proof_of_sale_count_entail_wit_13_4 : sale_count_entail_wit_13_4.
Axiom proof_of_sale_count_entail_wit_13_5 : sale_count_entail_wit_13_5.
Axiom proof_of_sale_count_entail_wit_13_6 : sale_count_entail_wit_13_6.
Axiom proof_of_sale_count_entail_wit_14_1 : sale_count_entail_wit_14_1.
Axiom proof_of_sale_count_entail_wit_14_2 : sale_count_entail_wit_14_2.
Axiom proof_of_sale_count_return_wit_1 : sale_count_return_wit_1.
Axiom proof_of_sale_count_partial_solve_wit_1 : sale_count_partial_solve_wit_1.
Axiom proof_of_sale_count_partial_solve_wit_2 : sale_count_partial_solve_wit_2.
Axiom proof_of_sale_count_partial_solve_wit_3 : sale_count_partial_solve_wit_3.
Axiom proof_of_sale_count_partial_solve_wit_4 : sale_count_partial_solve_wit_4.
Axiom proof_of_sale_count_partial_solve_wit_5 : sale_count_partial_solve_wit_5.
Axiom proof_of_sale_count_partial_solve_wit_6 : sale_count_partial_solve_wit_6.
Axiom proof_of_sale_count_partial_solve_wit_7 : sale_count_partial_solve_wit_7.
Axiom proof_of_sale_count_partial_solve_wit_8 : sale_count_partial_solve_wit_8.
Axiom proof_of_sale_count_partial_solve_wit_9 : sale_count_partial_solve_wit_9.
Axiom proof_of_sale_count_partial_solve_wit_10 : sale_count_partial_solve_wit_10.
Axiom proof_of_sale_count_partial_solve_wit_11 : sale_count_partial_solve_wit_11.
Axiom proof_of_sale_count_partial_solve_wit_12 : sale_count_partial_solve_wit_12.
Axiom proof_of_sale_count_partial_solve_wit_13 : sale_count_partial_solve_wit_13.
Axiom proof_of_sale_count_partial_solve_wit_14_pure : sale_count_partial_solve_wit_14_pure.
Axiom proof_of_sale_count_partial_solve_wit_14 : sale_count_partial_solve_wit_14.
Axiom proof_of_sale_count_partial_solve_wit_15 : sale_count_partial_solve_wit_15.
Axiom proof_of_sale_count_partial_solve_wit_16 : sale_count_partial_solve_wit_16.
Axiom proof_of_sale_count_partial_solve_wit_17 : sale_count_partial_solve_wit_17.
Axiom proof_of_sale_count_partial_solve_wit_18 : sale_count_partial_solve_wit_18.
Axiom proof_of_sale_count_partial_solve_wit_19 : sale_count_partial_solve_wit_19.
Axiom proof_of_sale_count_partial_solve_wit_20 : sale_count_partial_solve_wit_20.
Axiom proof_of_sale_count_partial_solve_wit_21 : sale_count_partial_solve_wit_21.
Axiom proof_of_sale_count_partial_solve_wit_22 : sale_count_partial_solve_wit_22.
Axiom proof_of_sale_count_partial_solve_wit_23 : sale_count_partial_solve_wit_23.
Axiom proof_of_sale_count_partial_solve_wit_24 : sale_count_partial_solve_wit_24.
Axiom proof_of_sale_count_partial_solve_wit_25 : sale_count_partial_solve_wit_25.
Axiom proof_of_sale_count_partial_solve_wit_26 : sale_count_partial_solve_wit_26.
Axiom proof_of_sale_count_partial_solve_wit_27 : sale_count_partial_solve_wit_27.
Axiom proof_of_sale_count_partial_solve_wit_28 : sale_count_partial_solve_wit_28.
Axiom proof_of_sale_count_partial_solve_wit_29 : sale_count_partial_solve_wit_29.
Axiom proof_of_sale_count_partial_solve_wit_30 : sale_count_partial_solve_wit_30.
Axiom proof_of_sale_count_partial_solve_wit_31 : sale_count_partial_solve_wit_31.
Axiom proof_of_sale_count_partial_solve_wit_32 : sale_count_partial_solve_wit_32.
Axiom proof_of_sale_count_partial_solve_wit_33 : sale_count_partial_solve_wit_33.

End VC_Correct.
